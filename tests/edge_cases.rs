use bplustreemap::BPlusTreeMap;
use std::cell::Cell;
use std::cmp::Ordering;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};

#[derive(Debug)]
struct DropTracker {
    id: i32,
    live: Rc<Cell<usize>>,
    panic_on_clone_at: Option<Rc<Cell<usize>>>,
    panic_on_drop: bool,
}

impl DropTracker {
    fn new(id: i32, live: &Rc<Cell<usize>>) -> Self {
        live.set(live.get() + 1);
        Self {
            id,
            live: Rc::clone(live),
            panic_on_clone_at: None,
            panic_on_drop: false,
        }
    }

    fn with_clone_bomb(id: i32, live: &Rc<Cell<usize>>, bomb: &Rc<Cell<usize>>) -> Self {
        live.set(live.get() + 1);
        Self {
            id,
            live: Rc::clone(live),
            panic_on_clone_at: Some(Rc::clone(bomb)),
            panic_on_drop: false,
        }
    }
}

impl Clone for DropTracker {
    fn clone(&self) -> Self {
        if let Some(bomb) = &self.panic_on_clone_at {
            let rem = bomb.get();
            if rem == 0 {
                panic!("boom on clone");
            }
            bomb.set(rem - 1);
        }
        self.live.set(self.live.get() + 1);
        Self {
            id: self.id,
            live: Rc::clone(&self.live),
            panic_on_clone_at: self.panic_on_clone_at.clone(),
            panic_on_drop: self.panic_on_drop,
        }
    }
}

impl Drop for DropTracker {
    fn drop(&mut self) {
        let cur = self.live.get();
        assert!(cur > 0, "double drop detected for id {}", self.id);
        self.live.set(cur - 1);
        if self.panic_on_drop {
            panic!("boom on drop");
        }
    }
}

impl PartialEq for DropTracker {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for DropTracker {}
impl PartialOrd for DropTracker {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for DropTracker {
    fn cmp(&self, other: &Self) -> Ordering {
        self.id.cmp(&other.id)
    }
}

#[test]
fn zero_leaks_and_zero_double_drops() {
    let live = Rc::new(Cell::new(0));
    let n: i32 = if cfg!(miri) { 35 } else { 120 };

    {
        let mut map = BPlusTreeMap::new();
        for i in 0..n {
            map.insert(DropTracker::new(i, &live), DropTracker::new(i * 10, &live));
        }
        map.check_invariants();

        // Overwrites
        for i in (0..n).step_by(3) {
            let old = map.insert(DropTracker::new(i, &live), DropTracker::new(i * 20, &live));
            assert!(old.is_some());
        }

        // Clone + clone_from
        let mut cloned = map.clone();
        cloned.check_invariants();
        cloned.clone_from(&map);
        cloned.check_invariants();

        // split_off + append
        let mut right = cloned.split_off(&DropTracker::new(n / 2, &live));
        cloned.append(&mut right);
        assert!(right.is_empty());

        // extract_if + retain + remove + pop
        let _extracted: Vec<_> = cloned.extract_if(.., |k, _| k.id % 4 == 0).collect();
        cloned.retain(|k, _| k.id % 5 != 0);
        cloned.pop_first();
        cloned.pop_last();

        // Partial IntoIter drop
        let mut it = cloned.into_iter();
        let _ = it.next();
        let _ = it.next_back();
        drop(it);

        // Clear and drop original
        map.clear();
        assert!(map.is_empty());
    }

    assert_eq!(live.get(), 0, "leaked {} DropTracker instances", live.get());
}

#[test]
fn zst_keys_and_values() {
    static ZST_DROPS: AtomicUsize = AtomicUsize::new(0);

    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct ZstDrop;
    impl Drop for ZstDrop {
        fn drop(&mut self) {
            ZST_DROPS.fetch_add(1, AtomicOrdering::SeqCst);
        }
    }

    let mut m: BPlusTreeMap<(), ()> = BPlusTreeMap::new();
    assert_eq!(m.insert((), ()), None);
    assert_eq!(m.insert((), ()), Some(()));
    assert_eq!(m.len(), 1);
    assert_eq!(m.get(&()), Some(&()));
    m.check_invariants();
    assert_eq!(m.remove(&()), Some(()));
    assert!(m.is_empty());
    m.check_invariants();

    // Large map with ZST values
    let mut zm: BPlusTreeMap<i32, ZstDrop> = BPlusTreeMap::new();
    let n: i32 = if cfg!(miri) { 30 } else { 100 };
    let before = ZST_DROPS.load(AtomicOrdering::SeqCst);
    for i in 0..n {
        zm.insert(i, ZstDrop);
    }
    zm.check_invariants();
    let cloned = zm.clone();
    drop(zm);
    drop(cloned);
    assert_eq!(
        ZST_DROPS.load(AtomicOrdering::SeqCst) - before,
        (n * 2) as usize
    );
}

#[test]
fn panic_safety_clone_and_drop() {
    // 1. Panic during `K::clone` inside `LeafNode::split_and_insert` leaves map completely intact.
    let live = Rc::new(Cell::new(0));
    let bomb = Rc::new(Cell::new(usize::MAX));
    {
        let mut map = BPlusTreeMap::new();
        for i in 0..30 {
            map.insert(
                DropTracker::with_clone_bomb(i, &live, &bomb),
                DropTracker::new(i, &live),
            );
        }
        map.check_invariants();
        let len_before = map.len();

        // Trigger clone panic on the very next leaf split.
        bomb.set(0);
        let res = catch_unwind(AssertUnwindSafe(|| {
            for i in 30..60 {
                map.insert(
                    DropTracker::with_clone_bomb(i, &live, &bomb),
                    DropTracker::new(i, &live),
                );
            }
        }));
        assert!(res.is_err(), "expected panic during split clone");
        bomb.set(usize::MAX);
        assert!(map.len() >= len_before);
        map.check_invariants();

        // 2. Panic halfway through `BPlusTreeMap::clone()` must not leak any cloned nodes!
        bomb.set(5);
        let res = catch_unwind(AssertUnwindSafe(|| {
            let _ = map.clone();
        }));
        assert!(res.is_err(), "expected panic during tree clone");
        bomb.set(usize::MAX);

        // 2b. Panic during `K::clone` inside `split_off` and disjoint `append` (`join_trees`)
        // must never leak or double-drop any nodes or keys.
        let mut split_map = map.clone();
        let split_key = DropTracker::new(1, &live);
        bomb.set(0);
        let _ = catch_unwind(AssertUnwindSafe(|| {
            let _ = split_map.split_off(&split_key);
        }));
        bomb.set(usize::MAX);
        split_map.check_invariants();
        drop(split_map);

        let mut left_j = BPlusTreeMap::new();
        let mut right_j = BPlusTreeMap::new();
        for i in 0..20 {
            left_j.insert(
                DropTracker::with_clone_bomb(i, &live, &bomb),
                DropTracker::new(i, &live),
            );
        }
        for i in 20..40 {
            right_j.insert(
                DropTracker::with_clone_bomb(i, &live, &bomb),
                DropTracker::new(i, &live),
            );
        }
        bomb.set(0);
        let _ = catch_unwind(AssertUnwindSafe(|| {
            left_j.append(&mut right_j);
        }));
        bomb.set(usize::MAX);
        left_j.check_invariants();
        right_j.check_invariants();
    }
    assert_eq!(live.get(), 0, "leaked {} trackers after clone panics", live.get());

    // 3. Panic inside `Drop::drop` during `clear` / `IntoIter::drop` still frees all other entries.
    let live2 = Rc::new(Cell::new(0));
    {
        let mut map = BPlusTreeMap::new();
        for i in 0..20 {
            let mut v = DropTracker::new(i, &live2);
            if i == 7 {
                v.panic_on_drop = true;
            }
            map.insert(DropTracker::new(i, &live2), v);
        }
        let res = catch_unwind(AssertUnwindSafe(|| {
            map.clear();
        }));
        assert!(res.is_err());
        assert!(map.is_empty());
    }
    assert_eq!(live2.get(), 0, "leaked {} trackers after clear drop panic", live2.get());

    let live3 = Rc::new(Cell::new(0));
    {
        let mut map = BPlusTreeMap::new();
        for i in 0..20 {
            let mut v = DropTracker::new(i, &live3);
            if i == 10 {
                v.panic_on_drop = true;
            }
            map.insert(DropTracker::new(i, &live3), v);
        }
        let mut it = map.into_iter();
        let _ = it.next();
        let res = catch_unwind(AssertUnwindSafe(|| {
            drop(it);
        }));
        assert!(res.is_err());
    }
    assert_eq!(live3.get(), 0, "leaked {} trackers after IntoIter drop panic", live3.get());
}

#[test]
fn compile_time_send_sync_and_covariance() {
    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}

    assert_send::<BPlusTreeMap<String, Vec<u8>>>();
    assert_sync::<BPlusTreeMap<String, Vec<u8>>>();
    assert_send::<bplustreemap::btree_map::Iter<'_, String, Vec<u8>>>();
    assert_sync::<bplustreemap::btree_map::Iter<'_, String, Vec<u8>>>();
    assert_send::<bplustreemap::btree_map::IterMut<'_, String, Vec<u8>>>();
    assert_sync::<bplustreemap::btree_map::IterMut<'_, String, Vec<u8>>>();
    assert_send::<bplustreemap::btree_map::IntoIter<String, Vec<u8>>>();
    assert_sync::<bplustreemap::btree_map::IntoIter<String, Vec<u8>>>();
    assert_send::<bplustreemap::btree_map::Range<'_, String, Vec<u8>>>();
    assert_sync::<bplustreemap::btree_map::Range<'_, String, Vec<u8>>>();
    assert_send::<bplustreemap::btree_map::RangeMut<'_, String, Vec<u8>>>();
    assert_sync::<bplustreemap::btree_map::RangeMut<'_, String, Vec<u8>>>();

    // Covariance over K and V: BPlusTreeMap<&'static str, &'static str> coerces to shorter `'a`.
    fn shorten<'a>(
        m: BPlusTreeMap<&'static str, &'static str>,
    ) -> BPlusTreeMap<&'a str, &'a str> {
        m
    }
    let m = BPlusTreeMap::from([("a", "b")]);
    let m2 = shorten(m);
    assert_eq!(m2.get("a"), Some(&"b"));
}
