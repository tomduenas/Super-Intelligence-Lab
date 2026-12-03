import OMAReductions.R_oeis_a218754_R1

namespace OeisA218754R1H1

set_option maxRecDepth 8000

private def sp53 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def checkDivs (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => if n < p * p then true else if n % p == 0 then false else checkDivs n rest

private lemma checkDivs_sound : ∀ (L : List ℕ) (n : ℕ),
    L.Pairwise (· ≤ ·) → checkDivs n L = true → ∀ p ∈ L, p * p ≤ n → n % p ≠ 0
  | [], _, _, _, _, hp, _ => nomatch hp
  | q :: rest, n, hsort, hchk, p, hp, hsq => by
      simp only [checkDivs] at hchk
      split_ifs at hchk with hlt hmod
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · omega
        · have hqp : q ≤ p := (List.pairwise_cons.mp hsort).1 p hmem
          have : q * q ≤ p * p := Nat.mul_le_mul hqp hqp
          omega
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · simpa using hmod
        · exact checkDivs_sound rest n (List.pairwise_cons.mp hsort).2 hchk p hmem hsq

private lemma checkDivs_complete : ∀ (L : List ℕ) (n : ℕ),
    n.Prime → (∀ p ∈ L, 2 ≤ p) → checkDivs n L = true
  | [], _, _, _ => rfl
  | q :: rest, n, hn, h2 => by
      simp only [checkDivs]
      split_ifs with hlt hmod
      · rfl
      · exfalso
        have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        have hq2 : 2 ≤ q := h2 q (List.mem_cons_self ..)
        rcases hn.eq_one_or_self_of_dvd q hdvd with h1 | rfl
        · omega
        · nlinarith
      · exact checkDivs_complete rest n hn (fun p hp => h2 p (List.mem_cons_of_mem _ hp))

private def isPrime3156 (n : ℕ) : Bool := 2 ≤ n && checkDivs n sp53

private lemma sp53_sorted : sp53.Pairwise (· ≤ ·) := by decide

private lemma isPrime3156_sound {n : ℕ} (hn : n ≤ 3156) (h : isPrime3156 n = true) : n.Prime := by
  simp only [isPrime3156, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ 56 := by nlinarith
  have hmem : n.minFac ∈ sp53 := by
    have hall : ∀ q ∈ Finset.range 57, q.Prime → q ∈ sp53 := by decide
    exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
  exact checkDivs_sound sp53 n sp53_sorted h.2 n.minFac hmem hsq (Nat.mod_eq_zero_of_dvd hdvd)

private lemma isPrime3156_complete {n : ℕ} (hn : n.Prime) : isPrime3156 n = true := by
  simp only [isPrime3156, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hn.two_le, checkDivs_complete sp53 n hn ?_⟩
  have h : ∀ p ∈ sp53, 2 ≤ p := by decide
  exact h

private def sp3156 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137]

private lemma sp3156_sorted : sp3156.Pairwise (· ≤ ·) := by decide

private def checkRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, P => P lo
  | d + 1, lo, P => checkRange d lo P && checkRange d (lo + 2 ^ d) P

private lemma checkRange_sound : ∀ (d lo : ℕ) (P : ℕ → Bool),
    checkRange d lo P = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → P k = true
  | 0, lo, P, h, k, h1, h2 => by
      have hk : k = lo := by omega
      subst hk; exact h
  | d + 1, lo, P, h, k, h1, h2 => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hmid : k < lo + 2 ^ d
      · exact checkRange_sound d lo P h.1 k h1 hmid
      · exact checkRange_sound d (lo + 2 ^ d) P h.2 k (by omega) (by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega)

set_option maxHeartbeats 2000000 in
private lemma sp3156_covers_chk :
    checkRange 12 0 (fun q => decide (3156 < q) || !isPrime3156 q || sp3156.any (· == q)) = true := by
  decide

private def isPrimeBig (n : ℕ) : Bool := 2 ≤ n && checkDivs n sp3156

private lemma isPrimeBig_sound {n : ℕ} (hn : n ≤ 9966419) (h : isPrimeBig n = true) : n.Prime := by
  simp only [isPrimeBig, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ 3156 := by nlinarith
  have hmem : n.minFac ∈ sp3156 := by
    have hc := checkRange_sound 12 0 _ sp3156_covers_chk n.minFac (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hc
    rcases hc with (hgt | hnp') | ⟨r, hr, rfl⟩
    · omega
    · exact absurd (isPrime3156_complete hp) (by simp [hnp'])
    · exact hr
  exact checkDivs_sound sp3156 n sp3156_sorted h.2 n.minFac hmem hsq (Nat.mod_eq_zero_of_dvd hdvd)

private def checkOne (n q : ℕ) : Bool :=
  let c := if n % 2 == 0 then 1 else 2
  let p := n - c * q
  let P := p * p + 3 * p * q + q * q
  decide (c * q ≤ n) && decide (2 * q ≤ n) &&
  decide (q ≤ 3156) && decide (p ≤ 3156) && decide (P ≤ 9966419) &&
  isPrime3156 q && isPrime3156 p && isPrimeBig P

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n0, q :: rest => checkOne n0 q && checkChunk (n0 + 1) rest

private lemma checkChunk_get {n0 : ℕ} :
    ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length),
      checkChunk n0 L = true → checkOne (n0 + i) L[i] = true
  | [], _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | _ :: _, 0, _, h => by simp only [checkChunk, Bool.and_eq_true] at h; simpa using h.1
  | _ :: rest, i + 1, hi, h => by
      simp only [checkChunk, Bool.and_eq_true] at h
      have ih := checkChunk_get rest i (by simpa using hi) h.2
      have heq : n0 + 1 + i = n0 + (i + 1) := by omega
      simpa [heq] using ih

private lemma c_eq_mod (n : ℕ) : OMA.S_oeis_a218754.c n = if n % 2 == 0 then 1 else 2 := by
  unfold OMA.S_oeis_a218754.c
  by_cases h : n % 2 = 0 <;> simp [Nat.even_iff, h]

private lemma solve_chunk (n0 : ℕ) (L : List ℕ) (hok : checkChunk n0 L = true)
    (i : ℕ) (hi : i < L.length) {n : ℕ} (hn : n0 + i = n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧
      (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨hcq, h2q⟩, hqle⟩, hple⟩, hPle⟩, hqp⟩, hpp⟩, hPp⟩ := h1
  let c := if n % 2 == 0 then 1 else 2
  let q := L[i]
  let p := n - c * q
  refine ⟨p, q, isPrime3156_sound hple hpp, isPrime3156_sound hqle hqp, ?_, h2q, ?_⟩
  · rw [c_eq_mod]; dsimp only [p, c, q]; omega
  · have hPeq : p ^ 2 + 3 * p * q + q ^ 2 = p * p + 3 * p * q + q * q := by ring
    rw [hPeq]
    exact isPrimeBig_sound hPle hPp

private def ch0 : List ℕ := [7, 151, 61, 19, 29, 137, 41, 7, 67, 17, 137, 269, 13, 181, 349, 97, 11, 2, 19, 73, 37, 89, 23, 251, 89, 13, 13, 11, 269, 83, 5, 199, 67, 29, 5, 5, 53, 19, 109, 5, 5, 29, 37, 439, 19, 2, 3, 17, 19, 3, 331, 11, 23, 89, 13, 97, 13, 37, 29, 47, 47, 79, 13, 19]
set_option maxHeartbeats 2000000 in
private lemma ok0 : checkChunk 1188 ch0 = true := by decide
private lemma len0 : ch0.length = 64 := by decide
private def ch1 : List ℕ := [23, 2, 31, 13, 139, 13, 107, 251, 29, 271, 223, 2, 71, 71, 17, 37, 31, 19, 11, 71, 43, 193, 211, 23, 179, 53, 47, 151, 3, 11, 3, 3, 5, 3, 277, 2, 71, 5, 7, 31, 3, 2, 5, 3, 5, 7, 7, 5, 3, 5, 13, 3, 73, 7, 5, 47, 5, 109, 7, 5, 149, 5, 101, 13]
set_option maxHeartbeats 2000000 in
private lemma ok1 : checkChunk 1252 ch1 = true := by decide
private lemma len1 : ch1.length = 64 := by decide
private def ch2 : List ℕ := [19, 7, 41, 101, 71, 79, 109, 13, 3, 17, 5, 3, 157, 179, 11, 5, 13, 7, 163, 19, 149, 137, 11, 61, 13, 11, 113, 107, 43, 13, 19, 157, 197, 11, 73, 79, 313, 13, 53, 29, 37, 103, 61, 19, 59, 239, 59, 67, 271, 19, 59, 83, 7, 139, 241, 41, 5, 293, 151, 7, 127, 2, 71, 41]
set_option maxHeartbeats 2000000 in
private lemma ok2 : checkChunk 1316 ch2 = true := by decide
private lemma len2 : ch2.length = 64 := by decide
private def ch3 : List ℕ := [19, 331, 103, 43, 191, 2, 5, 43, 61, 211, 101, 5, 19, 37, 103, 79, 107, 53, 31, 19, 109, 241, 3, 233, 31, 3, 7, 53, 47, 389, 43, 19, 673, 7, 5, 47, 7, 193, 97, 5, 101, 59, 163, 7, 211, 59, 107, 197, 5, 31, 7, 101, 659, 5, 53, 31, 139, 2, 71, 419, 41, 61, 3, 97]
set_option maxHeartbeats 2000000 in
private lemma ok3 : checkChunk 1380 ch3 = true := by decide
private lemma len3 : ch3.length = 64 := by decide
private def ch4 : List ℕ := [11, 3, 19, 127, 157, 61, 131, 101, 5, 43, 73, 11, 17, 5, 5, 139, 13, 31, 233, 5, 163, 7, 37, 137, 41, 11, 11, 229, 19, 13, 41, 131, 29, 127, 157, 181, 41, 11, 193, 97, 13, 29, 467, 53, 37, 499, 43, 19, 3, 47, 11, 3, 7, 2, 17, 59, 7, 241, 3, 2, 23, 3, 67, 7]
set_option maxHeartbeats 2000000 in
private lemma ok4 : checkChunk 1444 ch4 = true := by decide
private lemma len4 : ch4.length = 64 := by decide
private def ch5 : List ℕ := [61, 41, 17, 41, 23, 13, 3, 17, 29, 3, 67, 19, 37, 19, 83, 47, 31, 37, 607, 17, 5, 41, 47, 151, 73, 5, 3, 23, 47, 3, 7, 79, 17, 71, 103, 157, 223, 7, 239, 2, 167, 331, 19, 151, 263, 467, 5, 31, 157, 17, 47, 5, 7, 199, 19, 2, 113, 71, 7, 7, 97, 19, 11, 59]
set_option maxHeartbeats 2000000 in
private lemma ok5 : checkChunk 1508 ch5 = true := by decide
private lemma len5 : ch5.length = 64 := by decide
private def ch6 : List ℕ := [5, 7, 43, 2, 17, 5, 107, 409, 13, 11, 29, 2, 31, 67, 307, 107, 101, 131, 7, 271, 13, 13, 11, 71, 17, 7, 127, 109, 17, 149, 19, 163, 151, 2, 167, 197, 7, 79, 79, 29, 3, 17, 5, 3, 19, 5, 17, 5, 7, 19, 193, 2, 3, 251, 7, 3, 7, 59, 3, 41, 13, 3, 331, 7]
set_option maxHeartbeats 2000000 in
private lemma ok6 : checkChunk 1572 ch6 = true := by decide
private lemma len6 : ch6.length = 64 := by decide
private def ch7 : List ℕ := [17, 167, 67, 139, 3, 29, 5, 3, 43, 13, 157, 5, 137, 89, 41, 79, 103, 17, 83, 23, 19, 103, 277, 139, 41, 101, 43, 277, 181, 97, 239, 2, 11, 151, 7, 31, 53, 197, 53, 19, 19, 7, 41, 11, 11, 199, 19, 227, 113, 53, 17, 43, 571, 59, 131, 11, 29, 13, 31, 19, 389, 2, 31, 199]
set_option maxHeartbeats 2000000 in
private lemma ok7 : checkChunk 1636 ch7 = true := by decide
private lemma len7 : ch7.length = 64 := by decide
private def ch8 : List ℕ := [3, 19, 3, 2, 181, 3, 79, 137, 41, 71, 17, 211, 3, 53, 5, 3, 17, 97, 271, 5, 113, 29, 23, 463, 421, 2, 59, 17, 7, 31, 7, 139, 23, 17, 11, 7, 37, 2, 5, 569, 47, 211, 73, 5, 23, 2, 79, 73, 127, 41, 17, 71, 19, 43, 61, 23, 257, 113, 11, 331, 13, 131, 3, 167]
set_option maxHeartbeats 2000000 in
private lemma ok8 : checkChunk 1700 ch8 = true := by decide
private lemma len8 : ch8.length = 64 := by decide
private def ch9 : List ℕ := [11, 3, 67, 17, 47, 11, 11, 19, 73, 13, 173, 11, 17, 103, 151, 19, 71, 11, 5, 613, 43, 59, 179, 5, 5, 211, 7, 61, 83, 5, 11, 37, 19, 7, 101, 431, 11, 139, 13, 13, 191, 11, 17, 433, 61, 179, 23, 11, 23, 97, 13, 13, 5, 137, 41, 229, 79, 5, 383, 17, 13, 79, 37, 2]
set_option maxHeartbeats 2000000 in
private lemma ok9 : checkChunk 1764 ch9 = true := by decide
private lemma len9 : ch9.length = 64 := by decide
private def ch10 : List ℕ := [17, 41, 7, 619, 109, 23, 101, 23, 59, 7, 7, 101, 131, 59, 233, 103, 181, 7, 59, 197, 17, 211, 103, 71, 443, 53, 23, 277, 199, 67, 137, 29, 13, 139, 163, 37, 281, 17, 5, 283, 211, 61, 149, 5, 83, 13, 211, 67, 29, 23, 5, 79, 13, 79, 383, 2, 151, 31, 127, 263, 317, 11, 19, 79]
set_option maxHeartbeats 2000000 in
private lemma ok10 : checkChunk 1828 ch10 = true := by decide
private lemma len10 : ch10.length = 64 := by decide
private def ch11 : List ℕ := [3, 13, 23, 3, 7, 43, 31, 19, 11, 101, 233, 7, 31, 2, 5, 53, 37, 19, 3, 5, 5, 3, 41, 97, 37, 5, 11, 71, 19, 211, 199, 23, 11, 71, 179, 103, 151, 11, 107, 71, 19, 73, 181, 11, 59, 137, 7, 19, 7, 109, 53, 83, 73, 7, 67, 7, 47, 41, 17, 19, 283, 2, 53, 41]
set_option maxHeartbeats 2000000 in
private lemma ok11 : checkChunk 1892 ch11 = true := by decide
private lemma len11 : ch11.length = 64 := by decide
private def ch12 : List ℕ := [5, 67, 7, 379, 59, 5, 29, 7, 163, 7, 179, 17, 61, 31, 109, 131, 359, 107, 61, 211, 349, 73, 5, 89, 29, 211, 3, 2, 11, 3, 199, 37, 127, 89, 11, 29, 5, 73, 163, 11, 17, 5, 47, 139, 7, 11, 3, 2, 11, 3, 229, 5, 11, 29, 11, 31, 19, 17, 83, 11, 109, 73, 67, 11]
set_option maxHeartbeats 2000000 in
private lemma ok12 : checkChunk 1956 ch12 = true := by decide
private lemma len12 : ch12.length = 64 := by decide
private def ch13 : List ℕ := [41, 11, 5, 73, 73, 163, 317, 5, 11, 61, 157, 19, 5, 167, 41, 61, 409, 5, 41, 11, 13, 109, 3, 193, 173, 3, 17, 163, 31, 151, 53, 89, 23, 13, 103, 97, 59, 53, 47, 31, 43, 29, 83, 17, 113, 19, 37, 157, 191, 251, 31, 61, 3, 113, 71, 3, 7, 127, 127, 31, 17, 101, 43, 7]
set_option maxHeartbeats 2000000 in
private lemma ok13 : checkChunk 2020 ch13 = true := by decide
private lemma len13 : ch13.length = 64 := by decide
private def ch14 : List ℕ := [3, 67, 59, 3, 5, 211, 3, 19, 3, 3, 271, 3, 7, 17, 11, 431, 11, 31, 13, 7, 5, 47, 89, 103, 487, 5, 11, 11, 43, 13, 3, 13, 167, 3, 241, 19, 7, 11, 83, 173, 11, 43, 37, 7, 17, 191, 31, 109, 139, 73, 5, 2, 37, 67, 151, 5, 71, 281, 103, 97, 13, 2, 17, 2]
set_option maxHeartbeats 2000000 in
private lemma ok14 : checkChunk 2084 ch14 = true := by decide
private lemma len14 : ch14.length = 64 := by decide
private def ch15 : List ℕ := [7, 241, 13, 41, 53, 83, 11, 7, 367, 13, 47, 11, 19, 31, 19, 13, 11, 11, 5, 97, 307, 71, 107, 5, 59, 37, 163, 11, 89, 47, 97, 19, 307, 19, 3, 83, 5, 3, 607, 23, 101, 5, 11, 31, 103, 47, 41, 89, 107, 97, 37, 229, 71, 11, 59, 37, 61, 47, 179, 47, 127, 211, 31, 71]
set_option maxHeartbeats 2000000 in
private lemma ok15 : checkChunk 2148 ch15 = true := by decide
private lemma len15 : ch15.length = 64 := by decide
private def ch16 : List ℕ := [5, 173, 71, 109, 349, 2, 5, 179, 13, 61, 19, 5, 11, 41, 89, 163, 7, 139, 281, 59, 19, 13, 373, 7, 29, 47, 17, 79, 3, 19, 5, 3, 23, 103, 499, 2, 251, 149, 11, 19, 13, 233, 191, 17, 5, 97, 7, 19, 149, 5, 19, 157, 43, 7, 29, 23, 17, 79, 3, 29, 3, 3, 61, 3]
set_option maxHeartbeats 2000000 in
private lemma ok16 : checkChunk 2212 ch16 = true := by decide
private lemma len16 : ch16.length = 64 := by decide
private def ch17 : List ℕ := [97, 2, 11, 29, 29, 19, 79, 167, 311, 17, 269, 73, 151, 11, 3, 179, 19, 3, 73, 29, 29, 383, 11, 31, 3, 31, 29, 3, 23, 433, 277, 7, 11, 11, 41, 19, 3, 167, 41, 3, 229, 103, 331, 11, 23, 41, 29, 43, 31, 29, 17, 23, 41, 61, 19, 29, 59, 167, 131, 61, 199, 47, 41, 101]
set_option maxHeartbeats 2000000 in
private lemma ok17 : checkChunk 2276 ch17 = true := by decide
private lemma len17 : ch17.length = 64 := by decide
private def ch18 : List ℕ := [29, 619, 349, 17, 3, 71, 5, 3, 37, 19, 3, 5, 139, 3, 3, 2, 47, 3, 17, 109, 19, 61, 23, 353, 53, 61, 79, 73, 71, 29, 37, 109, 103, 43, 263, 2, 19, 67, 67, 19, 47, 71, 5, 37, 3, 23, 149, 3, 7, 409, 7, 59, 59, 2, 11, 7, 7, 7, 47, 11, 29, 151, 13, 7]
set_option maxHeartbeats 2000000 in
private lemma ok18 : checkChunk 2340 ch18 = true := by decide
private lemma len18 : ch18.length = 64 := by decide
private def ch19 : List ℕ := [5, 11, 7, 37, 31, 5, 17, 359, 19, 7, 3, 13, 317, 3, 7, 139, 3, 349, 29, 3, 53, 7, 139, 17, 5, 29, 13, 19, 163, 5, 281, 47, 149, 43, 97, 29, 41, 29, 19, 13, 61, 2, 149, 53, 7, 19, 3, 29, 59, 3, 43, 7, 457, 73, 587, 11, 13, 19, 79, 2, 41, 131, 109, 67]
set_option maxHeartbeats 2000000 in
private lemma ok19 : checkChunk 2404 ch19 = true := by decide
private lemma len19 : ch19.length = 64 := by decide
private def ch20 : List ℕ := [31, 131, 11, 41, 73, 13, 163, 47, 29, 53, 11, 241, 103, 11, 5, 347, 11, 43, 19, 5, 347, 11, 67, 109, 109, 103, 281, 11, 37, 43, 277, 31, 53, 59, 373, 43, 421, 19, 107, 2, 61, 31, 37, 59, 53, 83, 41, 61, 79, 193, 251, 41, 17, 241, 283, 227, 3, 2, 5, 3, 241, 271, 107, 5]
set_option maxHeartbeats 2000000 in
private lemma ok20 : checkChunk 2468 ch20 = true := by decide
private lemma len20 : ch20.length = 64 := by decide
private def ch21 : List ℕ := [29, 37, 13, 97, 179, 17, 71, 61, 151, 59, 3, 2, 41, 3, 157, 13, 71, 461, 109, 79, 13, 2, 281, 2, 167, 67, 547, 139, 29, 29, 13, 73, 181, 13, 149, 137, 127, 61, 13, 241, 419, 113, 31, 13, 37, 223, 101, 149, 41, 19, 3, 2, 41, 3, 7, 577, 31, 29, 59, 101, 13, 7, 43, 79]
set_option maxHeartbeats 2000000 in
private lemma ok21 : checkChunk 2532 ch21 = true := by decide
private lemma len21 : ch21.length = 64 := by decide
private def ch22 : List ℕ := [137, 197, 7, 151, 97, 31, 269, 83, 83, 7, 229, 83, 167, 71, 17, 151, 109, 37, 71, 71, 59, 43, 331, 31, 3, 41, 13, 3, 3, 2, 47, 3, 97, 19, 73, 79, 53, 47, 13, 13, 79, 43, 191, 149, 47, 109, 853, 83, 23, 53, 67, 13, 211, 59, 41, 29, 5, 277, 523, 31, 197, 5, 241, 109]
set_option maxHeartbeats 2000000 in
private lemma ok22 : checkChunk 2596 ch22 = true := by decide
private lemma len22 : ch22.length = 64 := by decide
private def ch23 : List ℕ := [67, 79, 53, 2, 43, 67, 19, 23, 11, 149, 7, 61, 379, 47, 251, 59, 5, 7, 157, 11, 47, 5, 5, 937, 13, 19, 227, 5, 17, 241, 3, 41, 149, 3, 101, 43, 79, 2, 5, 269, 13, 19, 163, 5, 173, 17, 17, 37, 157, 19, 11, 311, 19, 13, 193, 2, 17, 2, 31, 181, 31, 11, 23, 17]
set_option maxHeartbeats 2000000 in
private lemma ok23 : checkChunk 2660 ch23 = true := by decide
private lemma len23 : ch23.length = 64 := by decide
private def ch24 : List ℕ := [31, 19, 37, 47, 107, 89, 23, 19, 3, 17, 3, 3, 7, 3, 31, 5, 29, 29, 53, 7, 241, 13, 167, 227, 227, 31, 31, 31, 59, 17, 41, 31, 109, 23, 5, 191, 11, 151, 43, 5, 11, 113, 47, 37, 151, 29, 29, 11, 5, 397, 523, 11, 89, 5, 47, 61, 13, 31, 5, 47, 71, 271, 37, 5]
set_option maxHeartbeats 2000000 in
private lemma ok24 : checkChunk 2724 ch24 = true := by decide
private lemma len24 : ch24.length = 64 := by decide
private def ch25 : List ℕ := [11, 71, 37, 31, 79, 13, 3, 2, 89, 3, 31, 11, 3, 41, 89, 3, 673, 43, 197, 2, 5, 439, 13, 11, 233, 5, 13, 7, 19, 53, 17, 11, 17, 379, 3, 13, 5, 3, 97, 13, 97, 5, 53, 41, 83, 127, 43, 17, 107, 17, 41, 31, 3, 89, 23, 3, 11, 67, 127, 47, 5, 29, 7, 79]
set_option maxHeartbeats 2000000 in
private lemma ok25 : checkChunk 2788 ch25 = true := by decide
private lemma len25 : ch25.length = 64 := by decide
private def ch26 : List ℕ := [103, 5, 233, 11, 5, 7, 307, 11, 41, 5, 59, 103, 31, 23, 47, 173, 7, 79, 13, 61, 293, 107, 41, 7, 127, 43, 167, 41, 19, 109, 79, 13, 773, 47, 29, 97, 241, 19, 47, 89, 59, 103, 211, 31, 17, 53, 41, 19, 211, 41, 23, 233, 71, 103, 139, 2, 431, 131, 67, 61, 79, 17, 5, 29]
set_option maxHeartbeats 2000000 in
private lemma ok26 : checkChunk 2852 ch26 = true := by decide
private lemma len26 : ch26.length = 64 := by decide
private def ch27 : List ℕ := [79, 103, 31, 5, 11, 59, 13, 43, 613, 11, 47, 587, 31, 331, 73, 11, 29, 83, 73, 13, 229, 17, 137, 41, 43, 181, 3, 107, 5, 3, 7, 97, 31, 5, 23, 59, 13, 7, 271, 103, 47, 1217, 41, 31, 43, 29, 83, 137, 11, 13, 109, 127, 5, 101, 17, 109, 223, 2, 3, 11, 97, 3, 211, 31]
set_option maxHeartbeats 2000000 in
private lemma ok27 : checkChunk 2916 ch27 = true := by decide
private lemma len27 : ch27.length = 64 := by decide
private def ch28 : List ℕ := [41, 131, 29, 43, 31, 151, 17, 17, 131, 139, 19, 79, 29, 53, 31, 79, 79, 293, 71, 41, 83]
set_option maxHeartbeats 2000000 in
private lemma ok28 : checkChunk 2980 ch28 = true := by decide
private lemma len28 : ch28.length = 21 := by decide

lemma solve_all {n : ℕ} (h1188 : 1188 ≤ n) (h3000 : n ≤ 3000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + OMA.S_oeis_a218754.c n * q ∧ 2 * q ≤ n ∧
      (p ^ 2 + 3 * p * q + q ^ 2).Prime := by
  have hq : (n - 1188) / 64 < 29 := by omega
  generalize hk : (n - 1188) / 64 = k at hq
  interval_cases k
  · exact solve_chunk 1188 ch0 ok0 (n - 1188) (by rw [len0]; omega) (by omega)
  · exact solve_chunk 1252 ch1 ok1 (n - 1252) (by rw [len1]; omega) (by omega)
  · exact solve_chunk 1316 ch2 ok2 (n - 1316) (by rw [len2]; omega) (by omega)
  · exact solve_chunk 1380 ch3 ok3 (n - 1380) (by rw [len3]; omega) (by omega)
  · exact solve_chunk 1444 ch4 ok4 (n - 1444) (by rw [len4]; omega) (by omega)
  · exact solve_chunk 1508 ch5 ok5 (n - 1508) (by rw [len5]; omega) (by omega)
  · exact solve_chunk 1572 ch6 ok6 (n - 1572) (by rw [len6]; omega) (by omega)
  · exact solve_chunk 1636 ch7 ok7 (n - 1636) (by rw [len7]; omega) (by omega)
  · exact solve_chunk 1700 ch8 ok8 (n - 1700) (by rw [len8]; omega) (by omega)
  · exact solve_chunk 1764 ch9 ok9 (n - 1764) (by rw [len9]; omega) (by omega)
  · exact solve_chunk 1828 ch10 ok10 (n - 1828) (by rw [len10]; omega) (by omega)
  · exact solve_chunk 1892 ch11 ok11 (n - 1892) (by rw [len11]; omega) (by omega)
  · exact solve_chunk 1956 ch12 ok12 (n - 1956) (by rw [len12]; omega) (by omega)
  · exact solve_chunk 2020 ch13 ok13 (n - 2020) (by rw [len13]; omega) (by omega)
  · exact solve_chunk 2084 ch14 ok14 (n - 2084) (by rw [len14]; omega) (by omega)
  · exact solve_chunk 2148 ch15 ok15 (n - 2148) (by rw [len15]; omega) (by omega)
  · exact solve_chunk 2212 ch16 ok16 (n - 2212) (by rw [len16]; omega) (by omega)
  · exact solve_chunk 2276 ch17 ok17 (n - 2276) (by rw [len17]; omega) (by omega)
  · exact solve_chunk 2340 ch18 ok18 (n - 2340) (by rw [len18]; omega) (by omega)
  · exact solve_chunk 2404 ch19 ok19 (n - 2404) (by rw [len19]; omega) (by omega)
  · exact solve_chunk 2468 ch20 ok20 (n - 2468) (by rw [len20]; omega) (by omega)
  · exact solve_chunk 2532 ch21 ok21 (n - 2532) (by rw [len21]; omega) (by omega)
  · exact solve_chunk 2596 ch22 ok22 (n - 2596) (by rw [len22]; omega) (by omega)
  · exact solve_chunk 2660 ch23 ok23 (n - 2660) (by rw [len23]; omega) (by omega)
  · exact solve_chunk 2724 ch24 ok24 (n - 2724) (by rw [len24]; omega) (by omega)
  · exact solve_chunk 2788 ch25 ok25 (n - 2788) (by rw [len25]; omega) (by omega)
  · exact solve_chunk 2852 ch26 ok26 (n - 2852) (by rw [len26]; omega) (by omega)
  · exact solve_chunk 2916 ch27 ok27 (n - 2916) (by rw [len27]; omega) (by omega)
  · exact solve_chunk 2980 ch28 ok28 (n - 2980) (by rw [len28]; omega) (by omega)

end OeisA218754R1H1

theorem OMA.solution : OMA.R_oeis_a218754_R1.H1 := fun _ h1188 h3000 =>
  OeisA218754R1H1.solve_all h1188 h3000
