use bplustreemap::BPlusTreeMap;
use bplustreemap::btree_map::{
    IntoIter, IntoKeys, IntoValues, Iter, IterMut, Keys, Range, RangeMut, Values, ValuesMut,
};
use std::collections::BTreeMap as StdBTreeMap;
use std::ops::Bound;

#[test]
fn iter_and_iter_mut_aliasing_stress() {
    let mut map = BPlusTreeMap::new();
    let n: i32 = if cfg!(miri) { 35 } else { 150 };
    for i in 0..n {
        map.insert(i * 2, i * 10);
    }

    // Forward + ExactSize + Fused
    let mut it = map.iter();
    assert_eq!(it.len(), n as usize);
    let mut collected = Vec::new();
    for (&k, &v) in it.by_ref() {
        collected.push((k, v));
    }
    assert_eq!(it.len(), 0);
    assert_eq!(it.next(), None);
    assert_eq!(it.next_back(), None);
    assert_eq!(
        collected,
        (0..n).map(|i| (i * 2, i * 10)).collect::<Vec<_>>()
    );

    // Interleaved front/back on Iter
    let mut it = map.iter();
    let cloned = it.clone();
    assert_eq!(cloned.count(), n as usize);
    let mut front = Vec::new();
    let mut back = Vec::new();
    let mut take_front = true;
    while it.len() > 0 {
        if take_front {
            let (&k, &v) = it.next().unwrap();
            front.push((k, v));
        } else {
            let (&k, &v) = it.next_back().unwrap();
            back.push((k, v));
        }
        take_front = !take_front;
    }
    back.reverse();
    front.extend(back);
    assert_eq!(front, collected);

    // Hold ALL `&mut V` references simultaneously across same and different leaves!
    // This directly validates Stacked Borrows / Tree Borrows soundness under Miri.
    let mut refs: Vec<(&i32, &mut i32)> = map.iter_mut().collect();
    for (k, v) in refs.iter_mut() {
        **v += **k;
    }
    drop(refs);

    for i in 0..n {
        assert_eq!(map.get(&(i * 2)), Some(&(i * 10 + i * 2)));
    }

    // Keys, Values, ValuesMut
    assert_eq!(map.keys().copied().collect::<Vec<_>>(), (0..n).map(|i| i * 2).collect::<Vec<_>>());
    assert_eq!(
        map.values().copied().collect::<Vec<_>>(),
        (0..n).map(|i| i * 12).collect::<Vec<_>>()
    );
    for v in map.values_mut().rev() {
        *v -= 1;
    }
    assert_eq!(
        map.values().copied().collect::<Vec<_>>(),
        (0..n).map(|i| i * 12 - 1).collect::<Vec<_>>()
    );
}

#[test]
fn into_iter_full_partial_and_drop() {
    let n: i32 = if cfg!(miri) { 30 } else { 120 };

    // Full forward drain
    let mut map = BPlusTreeMap::new();
    for i in 0..n {
        map.insert(i, format!("v{i}"));
    }
    let items: Vec<_> = map.into_iter().collect();
    assert_eq!(items.len(), n as usize);
    assert_eq!(items[0], (0, "v0".to_string()));
    assert_eq!(items[items.len() - 1], (n - 1, format!("v{}", n - 1)));

    // Interleaved front/back drain, then drop early with unconsumed middle leaves!
    let mut map = BPlusTreeMap::new();
    for i in 0..n {
        map.insert(i, format!("val_{i}"));
    }
    let mut it = map.into_iter();
    assert_eq!(it.len(), n as usize);
    assert_eq!(it.next(), Some((0, "val_0".to_string())));
    assert_eq!(it.next(), Some((1, "val_1".to_string())));
    assert_eq!(it.next_back(), Some((n - 1, format!("val_{}", n - 1))));
    assert_eq!(it.next_back(), Some((n - 2, format!("val_{}", n - 2))));
    assert_eq!(it.len(), (n - 4) as usize);
    assert!(!format!("{it:?}").is_empty());
    drop(it); // Must drop all remaining keys & String values without leak or double-drop!

    // Single-leaf partial drop
    let mut map = BPlusTreeMap::new();
    map.insert(1, "a".to_string());
    map.insert(2, "b".to_string());
    map.insert(3, "c".to_string());
    let mut it = map.into_iter();
    assert_eq!(it.next(), Some((1, "a".to_string())));
    drop(it);

    // IntoKeys / IntoValues
    let mut map = BPlusTreeMap::new();
    for i in 0..20 {
        map.insert(i, i * 10);
    }
    assert_eq!(map.into_keys().rev().collect::<Vec<_>>(), (0..20).rev().collect::<Vec<_>>());

    let mut map = BPlusTreeMap::new();
    for i in 0..20 {
        map.insert(i, i * 10);
    }
    assert_eq!(
        map.into_values().collect::<Vec<_>>(),
        (0..20).map(|i| i * 10).collect::<Vec<_>>()
    );
}

#[test]
fn range_and_range_mut_differential() {
    let mut map = BPlusTreeMap::new();
    let mut std_map = StdBTreeMap::new();

    // Even keys: 0, 2, 4, ..., 2*(n-1)
    let n: i32 = if cfg!(miri) { 20 } else { 60 };
    for i in 0..n {
        map.insert(i * 2, i);
        std_map.insert(i * 2, i);
    }

    let bounds_pts: Vec<i32> = if cfg!(miri) {
        vec![-2, 0, 1, 6, 7, 2 * n - 2, 2 * n]
    } else {
        vec![-3, 0, 1, 2, 10, 11, 40, 41, 2 * n - 2, 2 * n]
    };

    let make_bounds = |pt: i32| [Bound::Unbounded, Bound::Included(pt), Bound::Excluded(pt)];

    for &a in &bounds_pts {
        for &b in &bounds_pts {
            for sa in make_bounds(a) {
                for eb in make_bounds(b) {
                    let invalid = match (sa, eb) {
                        (Bound::Included(x), Bound::Included(y))
                        | (Bound::Included(x), Bound::Excluded(y))
                        | (Bound::Excluded(x), Bound::Included(y)) => x > y,
                        (Bound::Excluded(x), Bound::Excluded(y)) => x >= y,
                        _ => false,
                    };
                    if invalid {
                        continue;
                    }

                    let expected: Vec<_> = std_map.range((sa, eb)).collect();
                    let actual_fwd: Vec<_> = map.range((sa, eb)).collect();
                    assert_eq!(actual_fwd, expected, "range fwd mismatch for ({sa:?}, {eb:?})");

                    let expected_rev: Vec<_> = std_map.range((sa, eb)).rev().collect();
                    let actual_rev: Vec<_> = map.range((sa, eb)).rev().collect();
                    assert_eq!(actual_rev, expected_rev, "range rev mismatch for ({sa:?}, {eb:?})");
                }
            }
        }
    }

    // RangeMut simultaneous mutable references across leaf boundaries
    let mut mut_refs: Vec<(&i32, &mut i32)> = map.range_mut(4..=(2 * n - 6)).collect();
    for (_, v) in mut_refs.iter_mut() {
        **v += 100;
    }
    drop(mut_refs);
    for (_, v) in std_map.range_mut(4..=(2 * n - 6)) {
        *v += 100;
    }
    assert_eq!(
        map.iter().collect::<Vec<_>>(),
        std_map.iter().collect::<Vec<_>>()
    );
}

#[test]
#[should_panic(expected = "range start is greater than range end")]
fn range_panics_on_inverted_bounds_even_when_empty() {
    let map: BPlusTreeMap<i32, i32> = BPlusTreeMap::new();
    #[allow(clippy::reversed_empty_ranges)]
    let _ = map.range(5..3);
}

#[test]
#[should_panic(expected = "range start and end are equal and excluded")]
fn range_panics_on_equal_excluded_bounds_even_when_empty() {
    let map: BPlusTreeMap<i32, i32> = BPlusTreeMap::new();
    let _ = map.range((Bound::Excluded(5), Bound::Excluded(5)));
}

#[test]
fn iterator_defaults_and_debug() {
    assert_eq!(Iter::<i32, i32>::default().next(), None);
    assert_eq!(IterMut::<i32, i32>::default().next(), None);
    assert_eq!(IntoIter::<i32, i32>::default().next(), None);
    assert_eq!(Keys::<i32, i32>::default().next(), None);
    assert_eq!(Values::<i32, i32>::default().next(), None);
    assert_eq!(ValuesMut::<i32, i32>::default().next(), None);
    assert_eq!(IntoKeys::<i32, i32>::default().next(), None);
    assert_eq!(IntoValues::<i32, i32>::default().next(), None);
    assert_eq!(Range::<i32, i32>::default().next(), None);
    assert_eq!(RangeMut::<i32, i32>::default().next(), None);

    assert_eq!(format!("{:?}", Iter::<i32, i32>::default()), "[]");
    assert_eq!(format!("{:?}", Range::<i32, i32>::default()), "[]");
}
