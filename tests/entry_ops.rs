use bplustreemap::BPlusTreeMap;
use bplustreemap::btree_map::Entry;
use std::collections::BTreeMap as StdBTreeMap;

#[test]
fn entry_api_full_coverage() {
    let mut map: BPlusTreeMap<i32, i32> = BPlusTreeMap::new();
    assert!(map.first_entry().is_none());
    assert!(map.last_entry().is_none());

    // VacantEntry methods
    match map.entry(10) {
        Entry::Vacant(v) => {
            assert_eq!(v.key(), &10);
            assert!(!format!("{v:?}").is_empty());
            assert_eq!(v.into_key(), 10);
        }
        Entry::Occupied(_) => panic!("expected vacant"),
    }
    assert!(map.is_empty());

    // or_insert, or_insert_with, or_insert_with_key, or_default, and_modify, insert_entry
    *map.entry(10).or_insert(100) += 5;
    assert_eq!(map.get(&10), Some(&105));
    assert_eq!(map.entry(10).or_insert(999), &mut 105);

    map.entry(20).or_insert_with(|| 200);
    map.entry(30).or_insert_with_key(|k| k * 10);
    map.entry(40).or_default();
    assert_eq!(map.get(&40), Some(&0));

    map.entry(20).and_modify(|v| *v += 7).or_insert(0);
    assert_eq!(map.get(&20), Some(&207));
    map.entry(25).and_modify(|v| *v += 7).or_insert(250);
    assert_eq!(map.get(&25), Some(&250));

    let mut occ = map.entry(30).insert_entry(333);
    assert_eq!(occ.key(), &30);
    assert_eq!(occ.get(), &333);
    *occ.get_mut() = 334;
    assert_eq!(occ.insert(335), 334);
    assert!(!format!("{occ:?}").is_empty());
    assert_eq!(occ.remove_entry(), (30, 335));
    assert!(!map.contains_key(&30));

    let occ2 = map.entry(35).insert_entry(350);
    assert_eq!(occ2.remove(), 350);
    assert!(!map.contains_key(&35));

    // Stress VacantEntry::insert across leaf splits
    let n: i32 = if cfg!(miri) { 50 } else { 150 };
    for i in 0..n {
        let v = map.entry(i).or_insert_with_key(|k| k * 2);
        *v += 1;
        map.check_invariants();
    }

    // first_entry / last_entry mutation and removal
    {
        let mut first = map.first_entry().unwrap();
        assert_eq!(first.key(), &0);
        *first.get_mut() = -1;
        assert_eq!(first.remove_entry(), (0, -1));
    }
    {
        let mut last = map.last_entry().unwrap();
        let last_k = *last.key();
        assert_eq!(last.insert(-99), last_k * 2 + 1);
        assert_eq!(last.remove(), -99);
    }
    map.check_invariants();
}

#[test]
fn retain_and_extract_if_differential() {
    let mut map = BPlusTreeMap::new();
    let mut std_map = StdBTreeMap::new();
    let n: i32 = if cfg!(miri) { 35 } else { 200 };
    for i in 0..n {
        map.insert(i, i * 10);
        std_map.insert(i, i * 10);
    }

    // Sub-range extract_if
    let lo = n / 5;
    let hi = (n * 4) / 5;
    let got: Vec<_> = map
        .extract_if(lo..=hi, |k, v| {
            *v += 1;
            k % 3 == 0
        })
        .collect();
    let expected: Vec<_> = {
        let mut out = Vec::new();
        for (&k, v) in std_map.range_mut(lo..=hi) {
            *v += 1;
            if k % 3 == 0 {
                out.push((k, *v));
            }
        }
        for (k, _) in &out {
            std_map.remove(k);
        }
        out
    };
    assert_eq!(got, expected);
    map.check_invariants();
    assert_eq!(
        map.iter().collect::<Vec<_>>(),
        std_map.iter().collect::<Vec<_>>()
    );

    // Partial consumption of extract_if (drop early!)
    let mut partial_got = Vec::new();
    {
        let mut it = map.extract_if(.., |k, _| k % 2 == 0);
        for _ in 0..3 {
            if let Some(item) = it.next() {
                partial_got.push(item);
            }
        }
    }
    let partial_expected: Vec<_> = std_map
        .iter()
        .filter(|(k, _)| *k % 2 == 0)
        .take(3)
        .map(|(&k, &v)| (k, v))
        .collect();
    for (k, _) in &partial_expected {
        std_map.remove(k);
    }
    assert_eq!(partial_got, partial_expected);
    map.check_invariants();
    assert_eq!(
        map.iter().collect::<Vec<_>>(),
        std_map.iter().collect::<Vec<_>>()
    );

    #[cfg(not(miri))]
    {
        // Direct signature parity check with Rust 1.93 stable `std::collections::BTreeMap::extract_if`
        let mut m1 = BPlusTreeMap::new();
        let mut m2 = StdBTreeMap::new();
        for i in 0..30 {
            m1.insert(i, i);
            m2.insert(i, i);
        }
        let r1: Vec<_> = m1.extract_if(5..20, |k, _| k % 2 == 0).collect();
        let r2: Vec<_> = m2.extract_if(5..20, |k, _| k % 2 == 0).collect();
        assert_eq!(r1, r2);
    }

    // retain
    map.retain(|k, v| {
        *v *= 2;
        k % 5 != 0
    });
    std_map.retain(|k, v| {
        *v *= 2;
        k % 5 != 0
    });
    map.check_invariants();
    assert_eq!(
        map.iter().collect::<Vec<_>>(),
        std_map.iter().collect::<Vec<_>>()
    );

    // retain none
    map.retain(|_, _| false);
    assert!(map.is_empty());
    map.check_invariants();
}

#[test]
fn split_off_and_append_differential() {
    let n: i32 = if cfg!(miri) { 25 } else { 100 };

    for &split_key in &[-5, 0, 1, n / 2, n - 1, n, n + 5] {
        let mut map = BPlusTreeMap::new();
        let mut std_map = StdBTreeMap::new();
        for i in 0..n {
            map.insert(i * 2, i);
            std_map.insert(i * 2, i);
        }

        let right = map.split_off(&(split_key * 2));
        let std_right = std_map.split_off(&(split_key * 2));

        map.check_invariants();
        right.check_invariants();
        assert_eq!(
            map.iter().collect::<Vec<_>>(),
            std_map.iter().collect::<Vec<_>>()
        );
        assert_eq!(
            right.iter().collect::<Vec<_>>(),
            std_right.iter().collect::<Vec<_>>()
        );
    }

    // Append with overlaps and empty cases
    let mut a = BPlusTreeMap::new();
    let mut b = BPlusTreeMap::new();
    let mut sa = StdBTreeMap::new();
    let mut sb = StdBTreeMap::new();

    for i in 0..n {
        if i % 2 == 0 {
            a.insert(i, format!("a{i}"));
            sa.insert(i, format!("a{i}"));
        }
        if i % 3 == 0 {
            b.insert(i, format!("b{i}"));
            sb.insert(i, format!("b{i}"));
        }
    }

    a.append(&mut b);
    sa.append(&mut sb);
    a.check_invariants();
    b.check_invariants();
    assert!(b.is_empty());
    assert_eq!(a.iter().collect::<Vec<_>>(), sa.iter().collect::<Vec<_>>());

    // Append non-empty into empty
    let mut empty = BPlusTreeMap::new();
    empty.append(&mut a);
    empty.check_invariants();
    a.check_invariants();
    assert!(a.is_empty());
    assert_eq!(
        empty.iter().collect::<Vec<_>>(),
        sa.iter().collect::<Vec<_>>()
    );
}

#[test]
fn split_off_and_join_all_positions_and_heights() {
    let n: i32 = if cfg!(miri) { 32 } else { 120 };
    let base: BPlusTreeMap<i32, i32> = (0..n).map(|i| (i * 2, i * 10)).collect();
    base.check_invariants();
    let std_base: StdBTreeMap<i32, i32> = (0..n).map(|i| (i * 2, i * 10)).collect();

    // Split at every boundary (exact keys and gaps), then join back in BOTH directions
    // to exercise `left.height < right.height`, `==`, and `>` in `join_trees`.
    let step = if cfg!(miri) { 3 } else { 1 };
    for split_at in (-2..=(n * 2 + 2)).step_by(step) {
        let mut left = base.clone();
        let mut std_left = std_base.clone();

        let mut right = left.split_off(&split_at);
        let std_right = std_left.split_off(&split_at);

        left.check_invariants();
        right.check_invariants();
        assert_eq!(
            left.iter().collect::<Vec<_>>(),
            std_left.iter().collect::<Vec<_>>()
        );
        assert_eq!(
            right.iter().collect::<Vec<_>>(),
            std_right.iter().collect::<Vec<_>>()
        );

        // Disjoint append: left < right
        let mut l2 = left.clone();
        let mut r2 = right.clone();
        l2.append(&mut r2);
        l2.check_invariants();
        assert!(r2.is_empty());
        assert_eq!(l2, base);

        // Disjoint append: right > left (other_last < self_first path)
        right.append(&mut left);
        right.check_invariants();
        assert!(left.is_empty());
        assert_eq!(right, base);
    }
}

#[test]
fn from_iter_sorted_duplicates_and_mixed() {
    let n: i32 = if cfg!(miri) { 35 } else { 300 };

    // Purely sorted (tests every final-leaf occupancy remainder 1..leaf_cap)
    for len in 0..=n {
        if !cfg!(miri) || len % 3 == 0 || len < 10 {
            let m: BPlusTreeMap<i32, i32> = (0..len).map(|i| (i, i * 2)).collect();
            m.check_invariants();
            assert_eq!(m.len(), len as usize);
            assert_eq!(
                m.iter().map(|(&k, &v)| (k, v)).collect::<Vec<_>>(),
                (0..len).map(|i| (i, i * 2)).collect::<Vec<_>>()
            );
        }
    }

    // Sorted with duplicate keys (later value must win)
    let m: BPlusTreeMap<i32, i32> = (0..n).flat_map(|i| [(i, i), (i, i * 100)]).collect();
    m.check_invariants();
    assert_eq!(m.len(), n as usize);
    for i in 0..n {
        assert_eq!(m.get(&i), Some(&(i * 100)));
    }

    // Sorted prefix followed by out-of-order suffix
    let mixed: Vec<(i32, i32)> = (0..n)
        .map(|i| (i * 2, i))
        .chain((0..n).rev().map(|i| (i * 2 + 1, i * 10)))
        .collect();
    let m: BPlusTreeMap<i32, i32> = mixed.iter().copied().collect();
    let s: StdBTreeMap<i32, i32> = mixed.into_iter().collect();
    m.check_invariants();
    assert_eq!(m.iter().collect::<Vec<_>>(), s.iter().collect::<Vec<_>>());
}
