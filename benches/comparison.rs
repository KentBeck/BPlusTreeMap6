//! Head-to-head benchmark comparing `BPlusTreeMap` vs `std::collections::BTreeMap`.

use bplustreemap::BPlusTreeMap;
use std::collections::BTreeMap as StdBTreeMap;
use std::hint::black_box;
use std::time::{Duration, Instant};

fn bench_median<F: FnMut()>(warmup: usize, samples: usize, mut f: F) -> Duration {
    for _ in 0..warmup {
        f();
    }
    let mut times = Vec::with_capacity(samples);
    for _ in 0..samples {
        let start = Instant::now();
        f();
        times.push(start.elapsed());
    }
    times.sort();
    times[samples / 2]
}

fn report(name: &str, std_d: Duration, bplus_d: Duration) {
    let std_ms = std_d.as_secs_f64() * 1000.0;
    let bp_ms = bplus_d.as_secs_f64() * 1000.0;
    let ratio = std_ms / bp_ms;
    println!(
        "{name:<38} | std: {std_ms:8.3} ms | bplus: {bp_ms:8.3} ms | speedup: {ratio:5.2}x"
    );
}

fn make_random_keys(n: usize) -> Vec<u64> {
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    (0..n)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        })
        .collect()
}

fn main() {
    const N: usize = 100_000;
    let rand_keys = make_random_keys(N);

    println!("Benchmarking BPlusTreeMap vs std::collections::BTreeMap (N = {N})");
    println!("{:-<92}", "");

    // 1. Sequential insert (u64 -> u64)
    let std_t = bench_median(1, 5, || {
        let mut m = StdBTreeMap::new();
        for i in 0..N as u64 {
            m.insert(i, i);
        }
        black_box(m);
    });
    let bp_t = bench_median(1, 5, || {
        let mut m = BPlusTreeMap::new();
        for i in 0..N as u64 {
            m.insert(i, i);
        }
        black_box(m);
    });
    report("seq_insert (u64 -> u64)", std_t, bp_t);

    // 2. Random insert (u64 -> u64)
    let std_t = bench_median(1, 5, || {
        let mut m = StdBTreeMap::new();
        for (i, &k) in rand_keys.iter().enumerate() {
            m.insert(k, i as u64);
        }
        black_box(m);
    });
    let bp_t = bench_median(1, 5, || {
        let mut m = BPlusTreeMap::new();
        for (i, &k) in rand_keys.iter().enumerate() {
            m.insert(k, i as u64);
        }
        black_box(m);
    });
    report("rand_insert (u64 -> u64)", std_t, bp_t);

    // Build maps for read/scan benchmarks
    let mut std_u64 = StdBTreeMap::new();
    let mut bp_u64 = BPlusTreeMap::new();
    for (i, &k) in rand_keys.iter().enumerate() {
        std_u64.insert(k, i as u64);
        bp_u64.insert(k, i as u64);
    }

    // 3. Random point lookup hits & misses (u64 -> u64)
    let std_t = bench_median(2, 7, || {
        let mut sum = 0u64;
        for &k in &rand_keys {
            if let Some(&v) = std_u64.get(&k) {
                sum = sum.wrapping_add(v);
            }
        }
        black_box(sum);
    });
    let bp_t = bench_median(2, 7, || {
        let mut sum = 0u64;
        for &k in &rand_keys {
            if let Some(&v) = bp_u64.get(&k) {
                sum = sum.wrapping_add(v);
            }
        }
        black_box(sum);
    });
    report("rand_get_hit (u64 -> u64)", std_t, bp_t);

    let miss_keys: Vec<u64> = rand_keys.iter().map(|&k| k ^ 1).collect();
    let std_t = bench_median(2, 7, || {
        let mut sum = 0u64;
        for &k in &miss_keys {
            if let Some(&v) = std_u64.get(&k) {
                sum = sum.wrapping_add(v);
            }
        }
        black_box(sum);
    });
    let bp_t = bench_median(2, 7, || {
        let mut sum = 0u64;
        for &k in &miss_keys {
            if let Some(&v) = bp_u64.get(&k) {
                sum = sum.wrapping_add(v);
            }
        }
        black_box(sum);
    });
    report("rand_get_miss (u64 -> u64)", std_t, bp_t);

    // 4. Random point lookup hits with large values (u64 -> [u64; 16])
    let mut std_big = StdBTreeMap::new();
    let mut bp_big = BPlusTreeMap::new();
    for (i, &k) in rand_keys.iter().enumerate() {
        let val = [i as u64; 16];
        std_big.insert(k, val);
        bp_big.insert(k, val);
    }
    let std_t = bench_median(2, 7, || {
        let mut sum = 0u64;
        for &k in &rand_keys {
            if let Some(v) = std_big.get(&k) {
                sum = sum.wrapping_add(v[0]);
            }
        }
        black_box(sum);
    });
    let bp_t = bench_median(2, 7, || {
        let mut sum = 0u64;
        for &k in &rand_keys {
            if let Some(v) = bp_big.get(&k) {
                sum = sum.wrapping_add(v[0]);
            }
        }
        black_box(sum);
    });
    report("rand_get_hit (u64 -> [u64; 16])", std_t, bp_t);

    // 5. Full scan iter() (u64 -> u64, 10x)
    let std_t = bench_median(2, 9, || {
        let mut sum = 0u64;
        for _ in 0..10 {
            for (&k, &v) in std_u64.iter() {
                sum = sum.wrapping_add(k ^ v);
            }
        }
        black_box(sum);
    });
    let bp_t = bench_median(2, 9, || {
        let mut sum = 0u64;
        for _ in 0..10 {
            for (&k, &v) in bp_u64.iter() {
                sum = sum.wrapping_add(k ^ v);
            }
        }
        black_box(sum);
    });
    report("full_iter 10x (u64 -> u64)", std_t, bp_t);

    // 6. Full scan iter_mut() (u64 -> u64, 10x)
    let std_t = bench_median(2, 9, || {
        for _ in 0..10 {
            for (_, v) in std_u64.iter_mut() {
                *v = v.wrapping_add(1);
            }
        }
        black_box(std_u64.len());
    });
    let bp_t = bench_median(2, 9, || {
        for _ in 0..10 {
            for (_, v) in bp_u64.iter_mut() {
                *v = v.wrapping_add(1);
            }
        }
        black_box(bp_u64.len());
    });
    report("full_iter_mut 10x (u64 -> u64)", std_t, bp_t);

    // 7. Range scan (10% of map, 50x) + checksum parity assertion
    let lo = u64::MAX / 4;
    let hi = lo + u64::MAX / 10;
    let std_range_sum: u64 = std_u64
        .range(lo..hi)
        .fold(0u64, |a, (&k, &v)| a.wrapping_add(k ^ v));
    let bp_range_sum: u64 = bp_u64
        .range(lo..hi)
        .fold(0u64, |a, (&k, &v)| a.wrapping_add(k ^ v));
    assert_eq!(std_range_sum, bp_range_sum, "range checksum mismatch");
    let std_t = bench_median(2, 9, || {
        let mut sum = 0u64;
        for _ in 0..50 {
            for (&k, &v) in std_u64.range(lo..hi) {
                sum = sum.wrapping_add(k ^ v);
            }
        }
        black_box(sum);
    });
    let bp_t = bench_median(2, 9, || {
        let mut sum = 0u64;
        for _ in 0..50 {
            for (&k, &v) in bp_u64.range(lo..hi) {
                sum = sum.wrapping_add(k ^ v);
            }
        }
        black_box(sum);
    });
    report("range_scan 10% x50 (u64 -> u64)", std_t, bp_t);

    // 8. Random remove all (u64 -> u64)
    let std_t = bench_median(1, 5, || {
        let mut m = std_u64.clone();
        for &k in &rand_keys {
            black_box(m.remove(&k));
        }
    });
    let bp_t = bench_median(1, 5, || {
        let mut m = bp_u64.clone();
        for &k in &rand_keys {
            black_box(m.remove(&k));
        }
    });
    report("rand_remove_all (u64 -> u64)", std_t, bp_t);

    // 9. pop_first drain (u64 -> u64)
    let std_t = bench_median(1, 5, || {
        let mut m = std_u64.clone();
        let mut sum = 0u64;
        while let Some((k, v)) = m.pop_first() {
            sum = sum.wrapping_add(k ^ v);
        }
        black_box(sum);
    });
    let bp_t = bench_median(1, 5, || {
        let mut m = bp_u64.clone();
        let mut sum = 0u64;
        while let Some((k, v)) = m.pop_first() {
            sum = sum.wrapping_add(k ^ v);
        }
        black_box(sum);
    });
    report("pop_first_drain (u64 -> u64)", std_t, bp_t);

    // 10. Isolated split_off at midpoint (N = 100k)
    let mid = u64::MAX / 2;
    let mut std_times = Vec::with_capacity(5);
    let mut bp_times = Vec::with_capacity(5);
    for _ in 0..5 {
        let mut m = std_u64.clone();
        let t0 = Instant::now();
        let r = m.split_off(&mid);
        std_times.push(t0.elapsed());
        black_box((m, r));

        let mut m = bp_u64.clone();
        let t0 = Instant::now();
        let r = m.split_off(&mid);
        bp_times.push(t0.elapsed());
        black_box((m, r));
    }
    std_times.sort();
    bp_times.sort();
    report("split_off mid (N = 100k)", std_times[2], bp_times[2]);

    // 11. Isolated disjoint append (50k + 50k)
    let mut std_times = Vec::with_capacity(5);
    let mut bp_times = Vec::with_capacity(5);
    for _ in 0..5 {
        let mut a = std_u64.clone();
        let mut b = a.split_off(&mid);
        let t0 = Instant::now();
        a.append(&mut b);
        std_times.push(t0.elapsed());
        black_box(a);

        let mut a = bp_u64.clone();
        let mut b = a.split_off(&mid);
        let t0 = Instant::now();
        a.append(&mut b);
        bp_times.push(t0.elapsed());
        black_box(a);
    }
    std_times.sort();
    bp_times.sort();
    report("append disjoint 50k + 50k", std_times[2], bp_times[2]);

    // 12. Isolated overlapping append (50k evens + 50k odds)
    let std_even: StdBTreeMap<u64, u64> = (0..N as u64).step_by(2).map(|i| (i, i)).collect();
    let std_odd: StdBTreeMap<u64, u64> = (1..N as u64).step_by(2).map(|i| (i, i)).collect();
    let bp_even: BPlusTreeMap<u64, u64> = (0..N as u64).step_by(2).map(|i| (i, i)).collect();
    let bp_odd: BPlusTreeMap<u64, u64> = (1..N as u64).step_by(2).map(|i| (i, i)).collect();
    let mut std_times = Vec::with_capacity(5);
    let mut bp_times = Vec::with_capacity(5);
    for _ in 0..5 {
        let mut a = std_even.clone();
        let mut b = std_odd.clone();
        let t0 = Instant::now();
        a.append(&mut b);
        std_times.push(t0.elapsed());
        black_box(a);

        let mut a = bp_even.clone();
        let mut b = bp_odd.clone();
        let t0 = Instant::now();
        a.append(&mut b);
        bp_times.push(t0.elapsed());
        black_box(a);
    }
    std_times.sort();
    bp_times.sort();
    report("append overlapping 50k + 50k", std_times[2], bp_times[2]);

    // 13. FromIterator on sorted input (N = 100k)
    let std_t = bench_median(1, 5, || {
        let m: StdBTreeMap<u64, u64> = (0..N as u64).map(|i| (i, i)).collect();
        black_box(m);
    });
    let bp_t = bench_median(1, 5, || {
        let m: BPlusTreeMap<u64, u64> = (0..N as u64).map(|i| (i, i)).collect();
        black_box(m);
    });
    report("from_iter sorted (u64 -> u64)", std_t, bp_t);

    // 14. Small post-split maps (10k maps of N = 40)
    let std_t = bench_median(1, 5, || {
        let mut v = Vec::with_capacity(10_000);
        for _ in 0..10_000 {
            let mut m = StdBTreeMap::new();
            for i in 0..40u64 {
                m.insert(i, i);
            }
            v.push(m);
        }
        black_box(v);
    });
    let bp_t = bench_median(1, 5, || {
        let mut v = Vec::with_capacity(10_000);
        for _ in 0..10_000 {
            let mut m = BPlusTreeMap::new();
            for i in 0..40u64 {
                m.insert(i, i);
            }
            v.push(m);
        }
        black_box(v);
    });
    report("10k small maps (N = 40, post-split)", std_t, bp_t);

    // 15. Heap-allocated String keys (N = 50k)
    const NS: usize = 50_000;
    let str_keys: Vec<String> = rand_keys[..NS]
        .iter()
        .map(|k| format!("key-{k:016x}"))
        .collect();
    let std_t = bench_median(1, 5, || {
        let mut m = StdBTreeMap::new();
        for (i, k) in str_keys.iter().enumerate() {
            m.insert(k.clone(), i);
        }
        black_box(m);
    });
    let bp_t = bench_median(1, 5, || {
        let mut m = BPlusTreeMap::new();
        for (i, k) in str_keys.iter().enumerate() {
            m.insert(k.clone(), i);
        }
        black_box(m);
    });
    report("rand_insert (String -> usize, 50k)", std_t, bp_t);

    let std_str: StdBTreeMap<String, usize> = str_keys
        .iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), i))
        .collect();
    let bp_str: BPlusTreeMap<String, usize> = str_keys
        .iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), i))
        .collect();
    let std_t = bench_median(1, 5, || {
        let mut sum = 0usize;
        for k in &str_keys {
            if let Some(&v) = std_str.get(k) {
                sum = sum.wrapping_add(v);
            }
        }
        black_box(sum);
    });
    let bp_t = bench_median(1, 5, || {
        let mut sum = 0usize;
        for k in &str_keys {
            if let Some(&v) = bp_str.get(k) {
                sum = sum.wrapping_add(v);
            }
        }
        black_box(sum);
    });
    report("rand_get_hit (String -> usize, 50k)", std_t, bp_t);
}
