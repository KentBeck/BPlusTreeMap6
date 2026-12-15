use bplustreemap::BPlusTreeMap;
use std::collections::BTreeMap as StdBTreeMap;

#[test]
fn remove_ascending_descending_and_pop() {
    let mut map = BPlusTreeMap::new();
    let n: i32 = if cfg!(miri) { 45 } else { 300 };

    // Insert 0..n, then remove ascending (triggers merges & borrows from right).
    for i in 0..n {
        map.insert(i, i * 3);
    }
    map.check_invariants();

    for i in 0..n {
        assert_eq!(map.remove(&i), Some(i * 3));
        assert_eq!(map.remove(&i), None);
        map.check_invariants();
    }
    assert!(map.is_empty());

    // Insert 0..n, then remove descending (triggers merges & borrows from left).
    for i in 0..n {
        map.insert(i, i * 5);
    }
    for i in (0..n).rev() {
        assert_eq!(map.remove_entry(&i), Some((i, i * 5)));
        map.check_invariants();
    }
    assert!(map.is_empty());

    // Alternating pop_first and pop_last until empty.
    for i in 0..n {
        map.insert(i, i);
    }
    let mut lo = 0;
    let mut hi = n - 1;
    let mut front = true;
    while lo <= hi {
        if front {
            assert_eq!(map.pop_first(), Some((lo, lo)));
            lo += 1;
        } else {
            assert_eq!(map.pop_last(), Some((hi, hi)));
            hi -= 1;
        }
        front = !front;
        map.check_invariants();
    }
    assert_eq!(map.pop_first(), None);
    assert_eq!(map.pop_last(), None);
}

#[test]
fn differential_fuzz_insert_remove_pop() {
    let mut map = BPlusTreeMap::new();
    let mut std_map = StdBTreeMap::new();

    let mut state: u64 = 0xdead_beef_cafe_babe;
    let mut next_u64 = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };

    let steps = if cfg!(miri) { 120 } else { 4000 };
    let key_space: u64 = if cfg!(miri) { 40 } else { 200 };

    for step in 0..steps {
        let op = next_u64() % 10;
        let k = (next_u64() % key_space) as i32;

        match op {
            0..=4 => {
                // Insert / overwrite
                assert_eq!(map.insert(k, step), std_map.insert(k, step));
            }
            5..=7 => {
                // Remove / remove_entry
                if step % 2 == 0 {
                    assert_eq!(map.remove(&k), std_map.remove(&k));
                } else {
                    assert_eq!(map.remove_entry(&k), std_map.remove_entry(&k));
                }
            }
            8 => {
                assert_eq!(map.pop_first(), std_map.pop_first());
            }
            _ => {
                assert_eq!(map.pop_last(), std_map.pop_last());
            }
        }

        map.check_invariants();
        assert_eq!(map.len(), std_map.len());
        assert_eq!(map.first_key_value(), std_map.first_key_value());
        assert_eq!(map.last_key_value(), std_map.last_key_value());
        assert_eq!(map.get(&k), std_map.get(&k));
    }

    // Drain everything via pop_first and verify exact match with std BTreeMap.
    while !std_map.is_empty() {
        assert_eq!(map.pop_first(), std_map.pop_first());
        map.check_invariants();
    }
    assert!(map.is_empty());
}

#[cfg(feature = "delete_profile")]
#[test]
fn delete_profile_records_rebalance_activity() {
    let mut map = BPlusTreeMap::new();
    let n: i32 = if cfg!(miri) { 40 } else { 400 };
    for i in 0..n {
        map.insert(i, i);
    }
    assert_eq!(map.delete_profile(), bplustreemap::DeleteProfile::default());

    for i in 0..n {
        assert_eq!(map.remove(&i), Some(i));
    }
    let prof = map.delete_profile();
    assert!(prof.leaf_rebalance_checks > 0);
    assert!(prof.leaf_merges > 0);
    assert!(prof.branch_rebalance_checks > 0);
    assert!(prof.root_collapses > 0);

    map.reset_delete_profile();
    assert_eq!(map.delete_profile(), bplustreemap::DeleteProfile::default());
}
