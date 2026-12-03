use bplustreemap::BPlusTreeMap;
use std::collections::BTreeMap as StdBTreeMap;

#[test]
fn insert_ascending_descending_and_overwrites() {
    let mut map = BPlusTreeMap::new();
    assert!(map.is_empty());
    assert_eq!(map.len(), 0);
    assert_eq!(map.first_key_value(), None);
    assert_eq!(map.last_key_value(), None);
    map.check_invariants();

    let n: i32 = if cfg!(miri) { 45 } else { 200 };
    for i in 0..n {
        assert_eq!(map.insert(i, i * 10), None);
        map.check_invariants();
        assert_eq!(map.len(), (i + 1) as usize);
        assert_eq!(map.first_key_value(), Some((&0, &0)));
        assert_eq!(map.last_key_value(), Some((&i, &(i * 10))));
    }

    for i in 0..n {
        assert_eq!(map.get(&i), Some(&(i * 10)));
        assert_eq!(map.get_key_value(&i), Some((&i, &(i * 10))));
        assert!(map.contains_key(&i));
        *map.get_mut(&i).unwrap() += 1;
        assert_eq!(map.insert(i, i * 100), Some(i * 10 + 1));
        map.check_invariants();
    }
    assert_eq!(map.len(), n as usize);
    assert_eq!(map.get(&-1), None);
    assert_eq!(map.get(&n), None);

    map.clear();
    assert!(map.is_empty());
    map.check_invariants();

    let m: i32 = if cfg!(miri) { 40 } else { 150 };
    for i in (0..m).rev() {
        assert_eq!(map.insert(i, i), None);
        map.check_invariants();
        assert_eq!(map.first_key_value(), Some((&i, &i)));
        assert_eq!(map.last_key_value(), Some((&(m - 1), &(m - 1))));
    }
}

#[test]
fn insert_random_differential_and_borrowed_keys() {
    let mut map = BPlusTreeMap::new();
    let mut std_map = StdBTreeMap::new();

    let mut state: u64 = 0x1234_5678_9abc_def0;
    let steps = if cfg!(miri) { 60 } else { 300 };
    for step in 0..steps {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let k = ((state >> 32) % 120) as i32;
        assert_eq!(map.insert(k, step), std_map.insert(k, step));
        map.check_invariants();
        assert_eq!(map.len(), std_map.len());
        assert_eq!(map.first_key_value(), std_map.first_key_value());
        assert_eq!(map.last_key_value(), std_map.last_key_value());
    }

    for k in -5..125 {
        assert_eq!(map.get(&k), std_map.get(&k));
        assert_eq!(map.get_key_value(&k), std_map.get_key_value(&k));
    }

    // Borrowed &str lookup into String keys
    let mut smap = BPlusTreeMap::new();
    let sn = if cfg!(miri) { 20 } else { 50 };
    for i in 0..sn {
        smap.insert(format!("key_{i:03}"), i);
    }
    smap.check_invariants();
    for i in 0..sn {
        let q = format!("key_{i:03}");
        assert_eq!(smap.get(q.as_str()), Some(&i));
        assert!(smap.contains_key(q.as_str()));
    }
    assert_eq!(smap.get("missing"), None);
}
