import OMAReductions.R_oeis_a182662_R1

namespace OeisA182662R1H1

set_option maxRecDepth 8000

private def sp137 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private def isPrime18000 (n : ℕ) : Bool :=
  2 ≤ n && sp137.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime18000_iff {n : ℕ} (hn : n ≤ 18000) :
    isPrime18000 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime18000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hle : n.minFac ≤ 137 := by nlinarith
    have hmem : n.minFac ∈ sp137 := by
      have hall : ∀ q ∈ Finset.range 138, q.Prime → q ∈ sp137 := by decide
      exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
    rcases h.2 n.minFac hmem with hnot | hmod
    · exact hnot hsq
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isPrime18000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne]
    refine ⟨hp.two_le, fun p hpmem => ?_⟩
    have hpp : p.Prime := by
      have hall : ∀ q ∈ sp137, q.Prime := by decide
      exact hall p hpmem
    by_cases hsq : p * p ≤ n
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have heq : p = n := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hdvd
      have h2 := hpp.two_le
      nlinarith
    · exact Or.inl hsq

private def checkBlock : ℕ → ℕ → List ℕ → Bool
  | 0, _, L => L.isEmpty
  | steps + 1, x, L =>
      if isPrime18000 x then
        match L with
        | [] => false
        | p :: rest => (p == x) && checkBlock steps (x + 1) rest
      else
        checkBlock steps (x + 1) L

private lemma checkBlock_spec :
    ∀ steps x c (L : List ℕ),
      x + steps ≤ 18000 →
      c = Nat.count Nat.Prime x →
      checkBlock steps x L = true →
      c + L.length = Nat.count Nat.Prime (x + steps) ∧
      (∀ i (hi : i < L.length), L[i] = Nat.nth Nat.Prime (c + i))
  | 0, x, c, L, _, hc, hok => by
      simp only [checkBlock, List.isEmpty_iff] at hok
      subst hok
      exact ⟨by simpa using hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | steps + 1, x, c, L, hle, hc, hok => by
      simp only [checkBlock] at hok
      split_ifs at hok with hp
      · have hxp : x.Prime := (isPrime18000_iff (by omega)).mp hp
        cases L with
        | nil => simp at hok
        | cons p rest =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            have hc1 : c + 1 = Nat.count Nat.Prime (x + 1) := by
              rw [Nat.count_succ, if_pos hxp, hc]
            have ih := checkBlock_spec steps (x + 1) (c + 1) rest (by omega) hc1 hok.2
            refine ⟨?_, ?_⟩
            · have : x + 1 + steps = x + (steps + 1) := by omega
              rw [← this, ← ih.1]; simp; omega
            · intro i hi
              cases i with
              | zero =>
                  have hnth : Nat.nth Nat.Prime c = x := by rw [hc]; exact Nat.nth_count hxp
                  simpa [hok.1] using hnth.symm
              | succ i' =>
                  have := ih.2 i' (by simpa using hi)
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      · have hxnp : ¬ x.Prime := fun h => hp ((isPrime18000_iff (by omega)).mpr h)
        have hc1 : c = Nat.count Nat.Prime (x + 1) := by
          rw [Nat.count_succ, if_neg hxnp, hc]; simp
        have ih := checkBlock_spec steps (x + 1) c L (by omega) hc1 hok
        have : x + 1 + steps = x + (steps + 1) := by omega
        exact ⟨by rw [← this]; exact ih.1, ih.2⟩

private def blk0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
set_option maxHeartbeats 1000000 in
private lemma blk0_ok : checkBlock 1000 0 blk0 = true := by decide
private lemma blk0_len : blk0.length = 168 := by decide
private def blk1 : List ℕ := [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999]
set_option maxHeartbeats 1000000 in
private lemma blk1_ok : checkBlock 1000 1000 blk1 = true := by decide
private lemma blk1_len : blk1.length = 135 := by decide
private def blk2 : List ℕ := [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999]
set_option maxHeartbeats 1000000 in
private lemma blk2_ok : checkBlock 1000 2000 blk2 = true := by decide
private lemma blk2_len : blk2.length = 127 := by decide
private def blk3 : List ℕ := [3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989]
set_option maxHeartbeats 1000000 in
private lemma blk3_ok : checkBlock 1000 3000 blk3 = true := by decide
private lemma blk3_len : blk3.length = 120 := by decide
private def blk4 : List ℕ := [4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999]
set_option maxHeartbeats 1000000 in
private lemma blk4_ok : checkBlock 1000 4000 blk4 = true := by decide
private lemma blk4_len : blk4.length = 119 := by decide

private def primesAll : List ℕ := blk0 ++ (blk1 ++ (blk2 ++ (blk3 ++ (blk4))))
private lemma primesAll_len : primesAll.length = 669 := by decide

private lemma primesAll_sound : ∀ k (hk : k < primesAll.length), primesAll[k] = Nat.nth Nat.Prime k := by
  have hc0 : (0 : ℕ) = Nat.count Nat.Prime 0 := by simp
  have h0 := checkBlock_spec 1000 0 0 blk0 (by omega) hc0 blk0_ok
  have hc1 : (168 : ℕ) = Nat.count Nat.Prime 1000 := by
    have := h0.1; rw [blk0_len] at this; simpa using this
  have h1 := checkBlock_spec 1000 1000 168 blk1 (by omega) hc1 blk1_ok
  have hc2 : (303 : ℕ) = Nat.count Nat.Prime 2000 := by
    have := h1.1; rw [blk1_len] at this; simpa using this
  have h2 := checkBlock_spec 1000 2000 303 blk2 (by omega) hc2 blk2_ok
  have hc3 : (430 : ℕ) = Nat.count Nat.Prime 3000 := by
    have := h2.1; rw [blk2_len] at this; simpa using this
  have h3 := checkBlock_spec 1000 3000 430 blk3 (by omega) hc3 blk3_ok
  have hc4 : (550 : ℕ) = Nat.count Nat.Prime 4000 := by
    have := h3.1; rw [blk3_len] at this; simpa using this
  have h4 := checkBlock_spec 1000 4000 550 blk4 (by omega) hc4 blk4_ok
  intro k hk
  have hklt : k < 669 := by rw [primesAll_len] at hk; exact hk
  simp only [primesAll]
  by_cases hb0 : k < 168
  · rw [List.getElem_append_left (by rw [blk0_len]; omega)]
    have hres := h0.2 k (by rw [blk0_len]; omega)
    simpa using hres
  rw [List.getElem_append_right (by rw [blk0_len]; omega)]
  simp only [blk0_len]
  by_cases hb1 : k < 303
  · rw [List.getElem_append_left (by rw [blk1_len]; omega)]
    have hres := h1.2 (k - 168) (by rw [blk1_len]; omega)
    have hidx : 168 + (k - 168) = k := by omega
    rw [hidx] at hres; exact hres
  rw [List.getElem_append_right (by rw [blk1_len]; omega)]
  simp only [blk1_len, Nat.sub_sub]
  by_cases hb2 : k < 430
  · rw [List.getElem_append_left (by rw [blk2_len]; omega)]
    have hres := h2.2 (k - 303) (by rw [blk2_len]; omega)
    have hidx : 303 + (k - 303) = k := by omega
    rw [hidx] at hres; exact hres
  rw [List.getElem_append_right (by rw [blk2_len]; omega)]
  simp only [blk2_len, Nat.sub_sub]
  by_cases hb3 : k < 550
  · rw [List.getElem_append_left (by rw [blk3_len]; omega)]
    have hres := h3.2 (k - 430) (by rw [blk3_len]; omega)
    have hidx : 430 + (k - 430) = k := by omega
    rw [hidx] at hres; exact hres
  rw [List.getElem_append_right (by rw [blk3_len]; omega)]
  simp only [blk3_len, Nat.sub_sub]
  have hres := h4.2 (k - 550) (by rw [blk4_len]; omega)
  have hidx : 550 + (k - 550) = k := by omega
  rw [hidx] at hres; exact hres

private def checkOne (n q : ℕ) : Bool :=
  if 12 % n == 0 then true
  else
    decide (1 ≤ q) && decide (q < n) && decide (q - 1 < primesAll.length) &&
    let p := n - q
    let v := 3 * (p + primesAll[q - 1]!)
    decide (v + 1 ≤ 18000) && isPrime18000 p && isPrime18000 (v - 1) && isPrime18000 (v + 1)

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n0, q :: rest => checkOne n0 q && checkChunk (n0 + 1) rest

private lemma checkChunk_get {n0 : ℕ} :
    ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length),
      checkChunk n0 L = true → checkOne (n0 + i) L[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by
      simp only [checkChunk, Bool.and_eq_true] at h
      simpa using h.1
  | _ :: rest, i + 1, hi, h => by
      simp only [checkChunk, Bool.and_eq_true] at h
      have ih := checkChunk_get rest i (by simpa using hi) h.2
      have heq : n0 + 1 + i = n0 + (i + 1) := by omega
      simpa [heq] using ih

private lemma solve_chunk (n0 : ℕ) (L : List ℕ) (hok : checkChunk n0 L = true)
    (i : ℕ) (hi : i < L.length) {n : ℕ} (hn : n0 + i = n) (hnd : ¬ (n ∣ 12)) :
    0 < OMA.S_oeis_a182662.a n := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  unfold checkOne at h1
  have hmod : (12 % n == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    exact hnd (Nat.dvd_of_mod_eq_zero h0)
  rw [if_neg (by simp [hmod])] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨hq1, hqn⟩, hqlt⟩, ⟨⟨⟨hvle, hpp⟩, hvm⟩, hvp⟩⟩ := h1
  set q := L[i]
  set p := n - q
  have hnq : n - p - 1 = q - 1 := by omega
  have hpr : primesAll[q - 1]! = Nat.nth Nat.Prime (n - p - 1) := by
    rw [hnq, getElem!_pos primesAll (q - 1) hqlt, primesAll_sound (q - 1) hqlt]
  have hp_prime : p.Prime := (isPrime18000_iff (by omega)).mp hpp
  have hvm_prime : (3 * (p + Nat.nth Nat.Prime (n - p - 1)) - 1).Prime := by
    rw [← hpr]; exact (isPrime18000_iff (by omega)).mp hvm
  have hvp_prime : (3 * (p + Nat.nth Nat.Prime (n - p - 1)) + 1).Prime := by
    rw [← hpr]; exact (isPrime18000_iff hvle).mp hvp
  have hfin : {x : ℕ | x < n ∧ x.Prime ∧
      (3 * (x + Nat.nth Nat.Prime (n - x - 1)) - 1).Prime ∧
      (3 * (x + Nat.nth Nat.Prime (n - x - 1)) + 1).Prime}.Finite :=
    (Set.finite_lt_nat n).subset (fun _ hx => hx.1)
  exact (Set.ncard_pos hfin).mpr ⟨p, by omega, hp_prime, hvm_prime, hvp_prime⟩

private def ch0 : List ℕ := [0, 0, 0, 0, 2, 0, 4, 3, 2, 7, 4, 0, 2, 7, 10, 11, 4, 5, 2, 9, 4, 3, 16, 7, 8, 7, 10, 5, 6, 11, 14, 3, 2, 3, 12, 7, 14, 21, 8, 11, 10, 19, 6, 3, 2, 9, 4, 17, 2, 7, 14, 9, 6, 7, 8, 19, 4, 5, 6, 29, 14, 3, 2, 3, 12, 7, 56, 25, 8, 11, 10, 25, 6, 3, 2, 9, 4, 31, 8, 7, 38, 41, 22, 5, 68, 33, 4, 5, 52, 67, 12, 3, 20, 23, 28, 49, 18, 27, 26, 63, 4, 65, 2, 31, 8, 35, 64, 49, 6, 31, 14, 15, 4, 77, 2, 13, 16, 45, 12, 11, 32, 15, 20, 11, 24, 13, 44, 25]
private lemma ok0 : checkChunk 1 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [126, 23, 18, 59, 6, 7, 28, 65, 6, 41, 2, 9, 4, 3, 40, 7, 14, 39, 80, 17, 12, 37, 38, 3, 2, 23, 24, 53, 18, 19, 122, 9, 114, 13, 60, 7, 34, 39, 54, 5, 20, 33, 4, 33, 106, 37, 12, 9, 14, 65, 48, 7, 108, 15, 16, 5, 118, 13, 30, 15, 8, 33, 28, 13, 30, 27, 28, 29, 4, 25, 2, 9, 10, 45, 4, 7, 24, 9, 28, 59, 60, 113, 30, 39, 2, 23, 42, 23, 78, 21, 20, 47, 24, 25, 56, 135, 68, 35, 88, 17, 36, 37, 40, 75, 54, 23, 36, 39, 64, 15, 16, 179, 14, 13, 20, 15, 12, 13, 14, 49, 16, 11, 10, 53, 62, 15, 32, 93]
private lemma ok1 : checkChunk 129 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [16, 31, 8, 9, 28, 69, 6, 7, 8, 109, 4, 5, 6, 29, 30, 3, 2, 3, 24, 7, 44, 27, 112, 9, 30, 25, 176, 3, 2, 213, 6, 5, 20, 91, 98, 21, 22, 23, 84, 19, 40, 17, 106, 101, 18, 19, 20, 23, 28, 37, 78, 15, 26, 143, 18, 35, 20, 31, 38, 35, 76, 49, 12, 37, 10, 15, 46, 11, 12, 9, 16, 57, 12, 47, 90, 15, 20, 27, 198, 19, 6, 25, 2, 9, 4, 71, 6, 7, 74, 29, 16, 65, 2, 73, 4, 3, 22, 7, 42, 39, 50, 5, 12, 29, 24, 3, 112, 11, 48, 83, 18, 97, 22, 23, 34, 55, 66, 7, 68, 65, 64, 5, 20, 31, 14, 3, 46, 17]
private lemma ok2 : checkChunk 257 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [12, 19, 50, 21, 16, 11, 18, 19, 62, 15, 78, 29, 14, 15, 86, 27, 12, 13, 6, 25, 74, 59, 10, 59, 12, 73, 10, 39, 30, 157, 66, 7, 28, 65, 22, 11, 48, 25, 4, 3, 36, 43, 6, 19, 8, 113, 34, 59, 2, 207, 34, 53, 4, 161, 122, 31, 32, 21, 46, 61, 62, 37, 14, 59, 48, 67, 12, 33, 94, 57, 82, 13, 74, 79, 16, 27, 28, 53, 62, 15, 8, 65, 70, 25, 6, 9, 38, 99, 30, 7, 32, 37, 10, 59, 22, 23, 98, 3, 22, 21, 42, 7, 56, 21, 56, 27, 4, 59, 2, 3, 28, 39, 18, 49, 38, 121, 38, 63, 16, 37, 42, 67, 86, 65, 22, 91, 12, 13]
private lemma ok3 : checkChunk 385 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [46, 23, 12, 29, 50, 19, 16, 11, 34, 65, 20, 15, 38, 63, 88, 41, 6, 7, 134, 65, 94, 91, 36, 49, 14, 39, 48, 167, 38, 79, 40, 21, 78, 37, 44, 27, 26, 27, 130, 113, 86, 31, 8, 123, 58, 91, 60, 111, 40, 59, 40, 7, 2, 43, 58, 5, 22, 29, 48, 3, 2, 27, 132, 19, 78, 55, 38, 113, 18, 35, 96, 37, 8, 29, 16, 79, 128, 27, 34, 15, 22, 25, 2, 19, 28, 21, 12, 31, 24, 123, 46, 11, 34, 107, 44, 31, 22, 9, 24, 155, 66, 7, 8, 23, 46, 5, 6, 27, 4, 3, 4, 11, 12, 69, 118, 27, 16, 11, 24, 25, 62, 15, 28, 23, 6, 25, 8, 141]
private lemma ok4 : checkChunk 513 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [34, 25, 2, 97, 38, 59, 4, 55, 2, 31, 34, 9, 22, 23, 8, 69, 10, 111, 6, 103, 18, 9, 4, 3, 34, 7, 14, 51, 38, 27, 12, 415, 30, 31, 2, 29, 16, 59, 36, 27, 140, 9, 64, 7, 8, 13, 88, 5, 6, 29, 74, 93, 2, 3, 108, 23, 6, 25, 8, 9, 28, 43, 2, 21, 106, 93, 6, 25, 108, 91, 70, 3, 22, 107, 24, 43, 40, 27, 156, 103, 12, 39, 22, 15, 42, 49, 18, 51, 20, 99, 12, 49, 92, 91, 8, 35, 10, 181, 6, 141, 14, 9, 4, 91, 2, 7, 130, 15, 6, 11, 18, 13, 100, 3, 12, 139, 74, 39, 8, 33, 10, 43, 6, 103, 14, 9, 120, 115]
private lemma ok5 : checkChunk 641 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [8, 163, 28, 81, 96, 5, 84, 37, 4, 45, 60, 203, 30, 39, 56, 125, 24, 43, 68, 27, 280, 183, 4, 41, 54, 121, 142, 35, 40, 55, 72, 31, 40, 339, 30, 71, 32, 33, 88, 51, 132, 37, 50, 129, 16, 87, 82, 19, 200, 61, 86, 167, 24, 13, 72, 115, 28, 75, 16, 71, 86, 33, 10, 99, 72, 61, 14, 9, 64, 65, 12, 149, 44, 69, 100, 5, 24, 103, 120, 19, 76, 23, 28, 41, 162, 15, 26, 123, 118, 5, 20, 73, 4, 3, 106, 77, 38, 123, 10, 59, 72, 137, 12, 9, 16, 51, 36, 13, 50, 15, 20, 93, 120, 19, 20, 3, 2, 33, 58, 61, 6, 9, 10, 123, 16, 7, 74, 9]
private lemma ok6 : checkChunk 769 ch6 = true := by decide
private lemma len6 : ch6.length = 128 := by decide
private def ch7 : List ℕ := [16, 15, 60, 73, 14, 15, 46, 45, 66, 49, 30, 49, 2, 29, 28, 53, 54, 27, 38, 9, 30, 41, 8, 9, 202, 179, 40, 5, 48, 99, 98, 51, 66, 23, 50, 3, 22, 107, 24, 53, 78, 51, 20, 101, 58, 35, 66, 57, 62, 65, 18, 41, 20, 63, 40, 33, 16, 281, 48, 93, 46, 17, 102, 31, 14, 43, 16, 27, 12, 37, 90, 15, 116, 93, 42, 35, 66, 55, 38, 9, 40, 49, 8, 27, 10, 41, 6, 55, 32, 9, 4, 21, 52, 7, 24, 39, 52, 107, 88, 85, 50, 51, 2, 141, 30, 49, 96, 21, 28, 29, 88, 97, 26, 27, 14, 93, 94, 17, 68, 33, 88, 41, 48, 11, 24, 55, 40, 15]
private lemma ok7 : checkChunk 897 ch7 = true := by decide
private lemma len7 : ch7.length = 128 := by decide
private def ch8 : List ℕ := [34, 107, 14, 31, 8, 47, 12, 85, 20, 21, 26, 53, 4, 19, 102, 63, 28, 9, 22, 91, 24, 7, 16, 27, 16, 29, 38, 19, 4, 3, 24, 37, 18, 25, 20, 47, 12, 65, 72, 157, 68, 35, 18, 17, 20, 9, 58, 9, 22, 77, 12, 7, 28, 15, 216, 11, 18, 13, 176, 87, 156, 53, 18, 79, 232, 123, 40, 59, 6, 97, 32, 9, 4, 77, 2, 7, 10, 51, 6, 11, 12, 9, 4, 69, 48, 7, 18, 61, 146, 5, 24, 23, 68, 27, 2, 23, 4, 25, 6, 15, 32, 23, 4, 19, 12, 91, 38, 45, 72, 11, 42, 43, 68, 191, 16, 91, 102, 133, 20, 15, 28, 53, 218, 55, 26, 99, 34, 113]
private lemma ok8 : checkChunk 1025 ch8 = true := by decide
private lemma len8 : ch8.length = 128 := by decide
private def ch9 : List ℕ := [2, 3, 2, 39, 138, 65, 36, 31, 10, 9, 66, 61, 14, 13, 64, 51, 6, 7, 42, 9, 20, 3, 78, 47, 68, 81, 56, 9, 18, 185, 134, 3, 32, 173, 6, 59, 60, 37, 4, 95, 96, 77, 14, 103, 46, 27, 12, 47, 30, 93, 94, 11, 34, 143, 56, 27, 38, 9, 48, 25, 192, 181, 44, 129, 54, 5, 102, 91, 4, 21, 30, 23, 38, 139, 14, 195, 100, 29, 18, 51, 20, 71, 34, 19, 44, 25, 38, 149, 18, 49, 62, 31, 8, 23, 16, 125, 12, 63, 38, 15, 4, 31, 642, 139, 44, 21, 72, 29, 38, 25, 62, 27, 298, 37, 18, 31, 236, 239, 34, 35, 60, 15, 26, 59, 40, 155, 308, 31]
private lemma ok9 : checkChunk 1153 ch9 = true := by decide
private lemma len9 : ch9.length = 128 := by decide
private def ch10 : List ℕ := [4, 3, 90, 61, 62, 37, 10, 59, 76, 11, 140, 9, 76, 45, 36, 7, 18, 21, 8, 119, 88, 19, 6, 3, 2, 29, 4, 17, 2, 27, 14, 21, 16, 11, 12, 19, 86, 15, 22, 149, 14, 45, 110, 21, 112, 23, 6, 31, 8, 11, 4, 35, 6, 27, 14, 9, 30, 19, 12, 217, 34, 45, 106, 17, 24, 39, 130, 27, 22, 23, 102, 25, 46, 117, 78, 59, 74, 129, 52, 101, 40, 71, 2, 45, 62, 39, 76, 41, 62, 153, 50, 89, 396, 71, 2, 73, 16, 17, 6, 73, 14, 15, 16, 3, 12, 13, 68, 15, 22, 99, 10, 71, 66, 21, 14, 69, 310, 31, 26, 361, 34, 35, 4, 5, 122, 85, 178, 41]
private lemma ok10 : checkChunk 1281 ch10 = true := by decide
private lemma len10 : ch10.length = 128 := by decide
private def ch11 : List ℕ := [106, 113, 30, 3, 40, 5, 202, 119, 50, 51, 92, 93, 12, 49, 164, 103, 44, 59, 28, 325, 102, 63, 58, 9, 132, 25, 8, 7, 28, 155, 6, 143, 138, 15, 4, 45, 208, 13, 164, 127, 22, 333, 18, 43, 92, 21, 152, 23, 58, 19, 36, 9, 274, 15, 30, 17, 14, 13, 28, 39, 16, 109, 38, 39, 2, 15, 108, 37, 50, 25, 106, 9, 48, 35, 164, 271, 104, 35, 6, 5, 308, 123, 4, 3, 22, 277, 8, 7, 10, 27, 6, 211, 102, 9, 4, 17, 198, 7, 18, 127, 16, 101, 40, 53, 30, 3, 88, 29, 28, 79, 38, 27, 28, 75, 40, 25, 26, 43, 74, 39, 36, 251, 38, 9, 214, 111, 24, 37]
private lemma ok11 : checkChunk 1409 ch11 = true := by decide
private lemma len11 : ch11.length = 128 := by decide
private def ch12 : List ℕ := [56, 91, 8, 113, 82, 55, 96, 21, 2, 95, 4, 97, 38, 67, 80, 71, 72, 11, 66, 69, 68, 65, 16, 121, 30, 51, 92, 15, 34, 83, 14, 15, 26, 111, 4, 13, 2, 31, 32, 177, 10, 89, 132, 27, 10, 131, 90, 25, 36, 7, 64, 89, 6, 7, 24, 21, 170, 27, 28, 43, 146, 27, 2, 273, 18, 71, 150, 21, 158, 183, 76, 59, 110, 121, 40, 15, 60, 17, 14, 67, 68, 21, 12, 67, 42, 21, 176, 11, 306, 19, 14, 49, 106, 9, 12, 65, 66, 7, 38, 65, 10, 55, 128, 33, 4, 15, 22, 77, 8, 75, 50, 21, 12, 67, 120, 51, 46, 45, 34, 49, 44, 51, 100, 209, 118, 49, 6, 7]
private lemma ok12 : checkChunk 1537 ch12 = true := by decide
private lemma len12 : ch12.length = 128 := by decide
private def ch13 : List ℕ := [28, 59, 4, 5, 2, 63, 4, 3, 46, 115, 12, 123, 56, 69, 100, 11, 68, 45, 62, 27, 114, 67, 68, 25, 190, 243, 82, 35, 96, 37, 116, 59, 4, 155, 2, 217, 34, 33, 94, 107, 48, 37, 40, 159, 100, 151, 48, 15, 92, 243, 114, 47, 18, 105, 62, 119, 120, 199, 30, 103, 62, 29, 28, 61, 60, 9, 74, 371, 112, 25, 12, 43, 44, 5, 160, 187, 32, 159, 2, 147, 108, 23, 78, 55, 8, 27, 30, 83, 6, 21, 224, 93, 4, 157, 26, 37, 28, 21, 54, 17, 44, 19, 74, 105, 16, 103, 18, 49, 52, 15, 34, 149, 120, 19, 230, 33, 34, 49, 170, 31, 32, 39, 10, 317, 12, 31, 208, 9]
private lemma ok13 : checkChunk 1665 ch13 = true := by decide
private lemma len13 : ch13.length = 128 := by decide
private def ch14 : List ℕ := [94, 11, 8, 7, 14, 45, 102, 103, 12, 15, 16, 3, 28, 29, 6, 25, 26, 27, 70, 25, 2, 25, 32, 75, 40, 31, 332, 9, 10, 39, 22, 23, 2, 67, 40, 5, 276, 7, 30, 21, 2, 263, 102, 35, 138, 27, 238, 93, 18, 53, 236, 61, 34, 35, 16, 59, 66, 117, 50, 65, 64, 23, 158, 33, 346, 165, 12, 137, 102, 51, 86, 251, 78, 19, 168, 79, 8, 9, 70, 83, 6, 7, 8, 29, 4, 5, 2, 147, 4, 3, 4, 125, 14, 13, 290, 57, 12, 23, 24, 45, 22, 135, 24, 23, 86, 21, 20, 23, 78, 71, 72, 121, 38, 83, 6, 19, 20, 37, 4, 179, 46, 91, 36, 39, 44, 17, 108, 167]
private lemma ok14 : checkChunk 1793 ch14 = true := by decide
private lemma len14 : ch14.length = 128 := by decide
private def ch15 : List ℕ := [14, 49, 16, 231, 12, 47, 14, 15, 128, 263, 198, 53, 66, 157, 74, 47, 58, 71, 8, 7, 10, 9, 64, 155, 32, 187, 46, 71, 102, 197, 44, 81, 4, 3, 292, 67, 78, 25, 86, 149, 30, 61, 86, 97, 308, 59, 144, 61, 96, 37, 58, 39, 22, 241, 192, 63, 146, 71, 66, 203, 102, 69, 76, 105, 34, 35, 54, 55, 230, 101, 114, 113, 20, 117, 116, 119, 46, 275, 198, 67, 14, 51, 52, 31, 12, 219, 58, 57, 22, 11, 188, 15, 64, 21, 114, 13, 30, 19, 8, 47, 28, 73, 6, 27, 26, 47, 150, 25, 2, 37, 154, 45, 22, 7, 24, 43, 136, 21, 60, 23, 12, 3, 64, 27, 34, 53, 18, 21]
private lemma ok15 : checkChunk 1921 ch15 = true := by decide
private lemma len15 : ch15.length = 128 := by decide
private def ch16 : List ℕ := [20, 101, 40, 41, 56, 61, 104, 39, 18, 55, 6, 187, 214, 131, 90, 37, 2, 153, 88, 15, 66, 223, 44, 19, 206, 87, 12, 49, 74, 25, 86, 11, 42, 43, 56, 97, 32, 33, 4, 509, 2, 7, 184, 39, 6, 5, 12, 85, 70, 59, 60, 11, 48, 19, 170, 125, 36, 43, 18, 27, 26, 29, 28, 25, 96, 27, 26, 33, 4, 55, 36, 91, 32, 41, 54, 211, 12, 39, 40, 65, 76, 143, 32, 21, 20, 51, 228, 109, 50, 49, 8, 29, 28, 43, 6, 91, 62, 35, 4, 17, 36, 151, 38, 15, 16, 71, 14, 13, 70, 15, 160, 23, 32, 25, 22, 11, 12, 85, 68, 31, 56, 9, 10, 19, 62, 111, 158, 35]
private lemma ok16 : checkChunk 2049 ch16 = true := by decide
private lemma len16 : ch16.length = 128 := by decide
private def ch17 : List ℕ := [78, 17, 26, 67, 28, 3, 40, 5, 104, 33, 74, 27, 52, 103, 38, 13, 130, 51, 112, 65, 56, 129, 286, 63, 48, 65, 200, 25, 62, 63, 54, 77, 72, 7, 208, 33, 6, 11, 102, 9, 4, 77, 562, 7, 18, 15, 16, 21, 198, 13, 6, 15, 86, 23, 148, 193, 30, 55, 14, 29, 30, 97, 240, 27, 28, 63, 40, 7, 66, 9, 68, 5, 232, 7, 12, 45, 2, 51, 174, 43, 6, 15, 22, 23, 48, 119, 200, 21, 62, 177, 154, 65, 48, 117, 34, 33, 4, 61, 2, 9, 140, 191, 66, 7, 218, 75, 16, 15, 174, 47, 14, 15, 2, 149, 138, 113, 86, 55, 44, 29, 10, 59, 60, 27, 88, 9, 100, 307]
private lemma ok17 : checkChunk 2177 ch17 = true := by decide
private lemma len17 : ch17.length = 128 := by decide
private def ch18 : List ℕ := [8, 9, 70, 39, 102, 247, 24, 259, 4, 3, 262, 23, 50, 49, 22, 99, 48, 35, 54, 37, 28, 257, 88, 19, 36, 37, 34, 81, 46, 181, 66, 133, 44, 51, 72, 31, 48, 49, 46, 71, 34, 139, 14, 51, 128, 111, 12, 173, 20, 151, 62, 47, 10, 77, 156, 27, 154, 155, 76, 25, 8, 159, 16, 27, 100, 29, 24, 15, 160, 3, 66, 37, 134, 45, 22, 111, 34, 35, 72, 97, 148, 99, 40, 91, 96, 9, 34, 21, 22, 17, 38, 19, 40, 5, 16, 247, 18, 3, 64, 15, 202, 29, 14, 127, 128, 27, 12, 119, 30, 25, 34, 33, 28, 79, 62, 27, 32, 65, 90, 25, 8, 33, 88, 77, 6, 149, 32, 159]
private lemma ok18 : checkChunk 2305 ch18 = true := by decide
private lemma len18 : ch18.length = 128 := by decide
private def ch19 : List ℕ := [76, 45, 142, 139, 44, 57, 22, 29, 4, 85, 2, 21, 74, 239, 30, 25, 2, 73, 28, 59, 54, 17, 108, 85, 58, 81, 22, 23, 38, 69, 22, 117, 24, 119, 170, 21, 158, 23, 12, 35, 90, 117, 8, 203, 10, 137, 6, 103, 34, 9, 16, 151, 8, 69, 14, 15, 66, 31, 14, 75, 16, 101, 48, 113, 74, 39, 100, 63, 262, 43, 30, 87, 298, 29, 136, 137, 6, 7, 74, 35, 66, 125, 158, 99, 40, 45, 60, 223, 44, 85, 134, 107, 216, 23, 68, 81, 106, 149, 58, 193, 56, 97, 124, 95, 256, 181, 158, 103, 68, 39, 106, 103, 162, 129, 44, 125, 102, 161, 168, 93, 154, 15, 156, 35, 14, 159, 92, 93]
private lemma ok19 : checkChunk 2433 ch19 = true := by decide
private lemma len19 : ch19.length = 128 := by decide
private def ch20 : List ℕ := [12, 349, 122, 91, 34, 23, 10, 101, 48, 177, 28, 441, 100, 31, 26, 37, 74, 161, 112, 181, 170, 51, 4, 111, 118, 203, 30, 45, 86, 113, 34, 43, 146, 15, 44, 93, 58, 139, 20, 123, 202, 63, 144, 137, 84, 309, 68, 17, 52, 151, 80, 165, 22, 327, 66, 7, 140, 79, 116, 27, 78, 13, 150, 3, 254, 35, 18, 77, 36, 163, 10, 89, 16, 77, 78, 85, 164, 87, 22, 7, 32, 301, 86, 227, 12, 169, 266, 31, 2, 111, 174, 73, 110, 61, 434, 9, 184, 41, 102, 183, 28, 69, 6, 5, 32, 255, 4, 191, 166, 121, 12, 25, 232, 125, 82, 67, 68, 139, 232, 23, 124, 35, 260, 51, 8, 93, 96, 139]
private lemma ok20 : checkChunk 2561 ch20 = true := by decide
private lemma len20 : ch20.length = 128 := by decide
private def ch21 : List ℕ := [6, 99, 34, 21, 4, 101, 2, 19, 50, 65, 232, 121, 18, 123, 16, 153, 34, 73, 90, 15, 62, 63, 118, 13, 20, 31, 158, 29, 28, 61, 12, 27, 10, 59, 46, 11, 108, 37, 16, 41, 190, 253, 24, 61, 40, 5, 114, 23, 6, 25, 56, 393, 34, 65, 2, 55, 68, 63, 288, 19, 66, 9, 38, 53, 22, 331, 108, 37, 64, 5, 52, 151, 50, 33, 232, 15, 426, 53, 14, 49, 62, 63, 88, 59, 62, 25, 82, 47, 10, 91, 48, 31, 14, 89, 30, 151, 8, 73, 46, 57, 22, 169, 84, 43, 4, 3, 84, 29, 44, 127, 8, 453, 24, 53, 6, 147, 122, 95, 4, 41, 350, 117, 80, 71, 94, 125, 38, 67]
private lemma ok21 : checkChunk 2689 ch21 = true := by decide
private lemma len21 : ch21.length = 128 := by decide
private def ch22 : List ℕ := [14, 51, 22, 109, 134, 175, 92, 21, 36, 35, 78, 97, 38, 117, 102, 35, 176, 15, 34, 33, 46, 89, 6, 111, 44, 75, 66, 151, 2, 93, 10, 45, 96, 31, 138, 9, 86, 207, 102, 107, 150, 61, 382, 111, 28, 59, 30, 3, 8, 29, 64, 25, 92, 27, 68, 39, 166, 97, 24, 39, 136, 27, 112, 23, 24, 25, 22, 107, 34, 35, 98, 199, 38, 101, 102, 55, 60, 37, 34, 59, 18, 19, 132, 63, 50, 479, 16, 17, 48, 19, 56, 117, 106, 91, 14, 51, 62, 27, 12, 73, 14, 31, 76, 11, 12, 61, 62, 27, 28, 9, 10, 25, 12, 387, 44, 95, 6, 91, 8, 49, 136, 21, 96, 23, 98, 25, 4, 107]
private lemma ok22 : checkChunk 2817 ch22 = true := by decide
private lemma len22 : ch22.length = 128 := by decide
private def ch23 : List ℕ := [204, 43, 144, 21, 92, 47, 202, 55, 110, 247, 38, 53, 18, 71, 108, 117, 208, 45, 106, 103, 12, 39, 50, 15, 72, 91, 14, 15, 154, 71, 12, 13, 140, 69, 8, 11, 10, 85, 186, 31, 14, 189, 84, 61, 86, 33, 154, 65, 150, 37, 32, 43, 44, 81, 36, 29]
private lemma ok23 : checkChunk 2945 ch23 = true := by decide
private lemma len23 : ch23.length = 56 := by decide

theorem h1 : OMA.R_oeis_a182662_R1.H1 := by
  intro n h1 h3000 hnd
  have hq : (n - 1) / 128 < 24 := by omega
  generalize hk : (n - 1) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 1 ch0 ok0 (n - 1) (by rw [len0]; omega) (by omega) hnd
  · exact solve_chunk 129 ch1 ok1 (n - 129) (by rw [len1]; omega) (by omega) hnd
  · exact solve_chunk 257 ch2 ok2 (n - 257) (by rw [len2]; omega) (by omega) hnd
  · exact solve_chunk 385 ch3 ok3 (n - 385) (by rw [len3]; omega) (by omega) hnd
  · exact solve_chunk 513 ch4 ok4 (n - 513) (by rw [len4]; omega) (by omega) hnd
  · exact solve_chunk 641 ch5 ok5 (n - 641) (by rw [len5]; omega) (by omega) hnd
  · exact solve_chunk 769 ch6 ok6 (n - 769) (by rw [len6]; omega) (by omega) hnd
  · exact solve_chunk 897 ch7 ok7 (n - 897) (by rw [len7]; omega) (by omega) hnd
  · exact solve_chunk 1025 ch8 ok8 (n - 1025) (by rw [len8]; omega) (by omega) hnd
  · exact solve_chunk 1153 ch9 ok9 (n - 1153) (by rw [len9]; omega) (by omega) hnd
  · exact solve_chunk 1281 ch10 ok10 (n - 1281) (by rw [len10]; omega) (by omega) hnd
  · exact solve_chunk 1409 ch11 ok11 (n - 1409) (by rw [len11]; omega) (by omega) hnd
  · exact solve_chunk 1537 ch12 ok12 (n - 1537) (by rw [len12]; omega) (by omega) hnd
  · exact solve_chunk 1665 ch13 ok13 (n - 1665) (by rw [len13]; omega) (by omega) hnd
  · exact solve_chunk 1793 ch14 ok14 (n - 1793) (by rw [len14]; omega) (by omega) hnd
  · exact solve_chunk 1921 ch15 ok15 (n - 1921) (by rw [len15]; omega) (by omega) hnd
  · exact solve_chunk 2049 ch16 ok16 (n - 2049) (by rw [len16]; omega) (by omega) hnd
  · exact solve_chunk 2177 ch17 ok17 (n - 2177) (by rw [len17]; omega) (by omega) hnd
  · exact solve_chunk 2305 ch18 ok18 (n - 2305) (by rw [len18]; omega) (by omega) hnd
  · exact solve_chunk 2433 ch19 ok19 (n - 2433) (by rw [len19]; omega) (by omega) hnd
  · exact solve_chunk 2561 ch20 ok20 (n - 2561) (by rw [len20]; omega) (by omega) hnd
  · exact solve_chunk 2689 ch21 ok21 (n - 2689) (by rw [len21]; omega) (by omega) hnd
  · exact solve_chunk 2817 ch22 ok22 (n - 2817) (by rw [len22]; omega) (by omega) hnd
  · exact solve_chunk 2945 ch23 ok23 (n - 2945) (by rw [len23]; omega) (by omega) hnd

end OeisA182662R1H1

theorem OMA.solution : OMA.R_oeis_a182662_R1.H1 := OeisA182662R1H1.h1
