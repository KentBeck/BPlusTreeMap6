//! Plug-compatibility verification suite.
//!
//! Runs the exact same test code against `std::collections::{BTreeMap, btree_map}` and
//! `bplustreemap::{BTreeMap, btree_map}` to guarantee drop-in API and behavioral parity.

macro_rules! compat_suite {
    ($mod_name:ident, $map_ty:path, $mod_path:path) => {
        mod $mod_name {
            use $map_ty as Map;
            use $mod_path as map_mod;
            use std::collections::hash_map::DefaultHasher;
            use std::hash::{Hash, Hasher};
            use std::ops::Bound;

            #[test]
            fn drop_in_core_api_and_traits() {
                // const fn new + Default + From + FromIterator + Extend
                const EMPTY: Map<i32, i32> = Map::new();
                assert!(EMPTY.is_empty());
                assert_eq!(EMPTY, Map::default());

                let mut m = Map::from([(3, "three"), (1, "one"), (2, "two")]);
                assert_eq!(m.len(), 3);
                assert_eq!(m[&1], "one");
                assert_eq!(m[&2], "two");
                assert_eq!(m[&3], "three");
                assert_eq!(format!("{m:?}"), r#"{1: "one", 2: "two", 3: "three"}"#);

                // Clone + PartialEq + Eq + Ord + Hash
                let m2 = m.clone();
                assert_eq!(m, m2);
                assert_eq!(m.cmp(&m2), std::cmp::Ordering::Equal);

                let hash_of = |x: &Map<i32, &str>| {
                    let mut h = DefaultHasher::new();
                    x.hash(&mut h);
                    h.finish()
                };
                assert_eq!(hash_of(&m), hash_of(&m2));

                // Extend owned & Extend copied refs
                m.extend([(4, "four"), (2, "TWO")]);
                assert_eq!(m[&2], "TWO");
                let extras = [(5, "five"), (6, "six")];
                m.extend(extras.iter().map(|(k, v)| (k, v)));
                assert_eq!(m.len(), 6);
                assert!(m < m2); // "TWO" < "two" lexicographically at key 2

                // FromIterator
                let collected: Map<i32, i32> = (0..40).map(|i| (i, i * i)).collect();
                assert_eq!(collected.len(), 40);
                assert_eq!(collected.first_key_value(), Some((&0, &0)));
                assert_eq!(collected.last_key_value(), Some((&39, &1521)));

                // Entry API through module re-export
                let mut e_map: Map<String, i32> = Map::new();
                match e_map.entry("alpha".to_string()) {
                    map_mod::Entry::Vacant(v) => {
                        v.insert(1);
                    }
                    map_mod::Entry::Occupied(_) => unreachable!(),
                }
                e_map
                    .entry("alpha".to_string())
                    .and_modify(|v| *v += 9)
                    .or_insert(0);
                assert_eq!(e_map["alpha"], 10);

                // Iterators & Range & RangeMut
                let mut r_map: Map<i32, i32> = (0..25).map(|i| (i, i)).collect();
                let sub: Vec<_> = r_map
                    .range((Bound::Excluded(5), Bound::Included(10)))
                    .map(|(&k, &v)| (k, v))
                    .collect();
                assert_eq!(sub, vec![(6, 6), (7, 7), (8, 8), (9, 9), (10, 10)]);

                for (_, v) in r_map.range_mut(10..15) {
                    *v *= 10;
                }
                assert_eq!(r_map[&10], 100);
                assert_eq!(r_map[&14], 140);
                assert_eq!(r_map[&15], 15);

                // split_off, append, retain, pop_first, pop_last
                let mut right = r_map.split_off(&12);
                assert_eq!(r_map.len(), 12);
                assert_eq!(right.len(), 13);
                r_map.append(&mut right);
                assert!(right.is_empty());
                assert_eq!(r_map.len(), 25);

                r_map.retain(|k, _| k % 2 == 0);
                assert_eq!(r_map.pop_first(), Some((0, 0)));
                assert_eq!(r_map.pop_last(), Some((24, 24)));

                // IntoIterator for &Map, &mut Map, Map
                let mut sum = 0;
                for (_, v) in &mut r_map {
                    *v += 1;
                }
                for (_, v) in &r_map {
                    sum += *v;
                }
                let consumed_sum: i32 = r_map.into_iter().map(|(_, v)| v).sum();
                assert_eq!(sum, consumed_sum);
            }

            #[test]
            #[should_panic(expected = "no entry found for key")]
            fn index_missing_panics() {
                let m: Map<i32, i32> = Map::from([(1, 10)]);
                let _ = m[&2];
            }
        }
    };
}

compat_suite!(std_btree, std::collections::BTreeMap, std::collections::btree_map);
compat_suite!(bplus_btree, bplustreemap::BTreeMap, bplustreemap::btree_map);
