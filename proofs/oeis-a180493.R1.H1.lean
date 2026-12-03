import OMAReductions.R_oeis_a180493_R1

namespace OeisA180493R1H1

set_option maxRecDepth 24000

private def sp89 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def isPrime8000 (n : ℕ) : Bool :=
  2 ≤ n && sp89.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime8000_iff {n : ℕ} (hn : n ≤ 8000) :
    isPrime8000 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime8000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hle : n.minFac ≤ 89 := by nlinarith
    have hmem : n.minFac ∈ sp89 := by
      have hall : ∀ q ∈ Finset.range 90, q.Prime → q ∈ sp89 := by decide
      exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
    rcases h.2 n.minFac hmem with hnot | hmod
    · exact hnot hsq
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isPrime8000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne]
    refine ⟨hp.two_le, fun p hpmem => ?_⟩
    have hpp : p.Prime := by
      have hall : ∀ q ∈ sp89, q.Prime := by decide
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
      if isPrime8000 x then
        match L with
        | [] => false
        | p :: rest => (p == x) && checkBlock steps (x + 1) rest
      else
        checkBlock steps (x + 1) L

private lemma checkBlock_spec :
    ∀ steps x c (L : List ℕ),
      x + steps ≤ 8000 →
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
      · have hxp : x.Prime := (isPrime8000_iff (by omega)).mp hp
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
      · have hxnp : ¬ x.Prime := fun h => hp ((isPrime8000_iff (by omega)).mpr h)
        have hc1 : c = Nat.count Nat.Prime (x + 1) := by
          rw [Nat.count_succ, if_neg hxnp, hc]; simp
        have ih := checkBlock_spec steps (x + 1) c L (by omega) hc1 hok
        have : x + 1 + steps = x + (steps + 1) := by omega
        exact ⟨by rw [← this]; exact ih.1, ih.2⟩

private def vpAux (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x % q == 0 then 1 + vpAux q fuel (x / q) else 0

private lemma vpAux_eq {q : ℕ} (hq : q.Prime) :
    ∀ fuel x, 0 < x → x < q ^ fuel → vpAux q fuel x = padicValNat q x
  | 0, x, hx, hlt => by simp at hlt; omega
  | fuel + 1, x, hx, hlt => by
      have : Fact q.Prime := ⟨hq⟩
      simp only [vpAux]
      split_ifs with hmod
      · have hdvd : q ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        have hpos : 0 < x / q := Nat.div_pos (Nat.le_of_dvd hx hdvd) hq.pos
        have hlt' : x / q < q ^ fuel := by
          rw [Nat.div_lt_iff_lt_mul hq.pos]
          simpa [pow_succ] using hlt
        rw [vpAux_eq hq fuel (x / q) hpos hlt']
        have hmul : x = q * (x / q) := (Nat.mul_div_cancel' hdvd).symm
        conv_rhs => rw [hmul]
        rw [padicValNat.mul hq.ne_zero hpos.ne', padicValNat.self hq.one_lt]
      · have hnd : ¬ q ∣ x := fun hdvd => hmod (by simp [Nat.mod_eq_zero_of_dvd hdvd])
        exact (padicValNat.eq_zero_of_not_dvd hnd).symm

private def vpFact (n q : ℕ) : ℕ :=
  (Finset.Ico 1 14).sum fun i => n / q ^ i

private lemma vpFact_eq {n q : ℕ} (hq : q.Prime) (hn : n < 2 ^ 14) :
    vpFact n q = padicValNat q n.factorial := by
  have : Fact q.Prime := ⟨hq⟩
  unfold vpFact
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hlt : n < q ^ 14 := lt_of_lt_of_le hn (Nat.pow_le_pow_left hq.two_le 14)
  exact (padicValNat_factorial (Nat.log_lt_of_lt_pow hn0 hlt)).symm

private def vpRemSum (p q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | cnt + 1, k, acc =>
      let r := p % k
      let acc' := if r % q == 0 then acc + vpAux q 14 r else acc
      vpRemSum p q cnt (k + 1) acc'

private lemma vpRemSum_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp8 : p ≤ 8000) :
    ∀ cnt k acc, 2 ≤ k → k + cnt ≤ p →
      vpRemSum p q cnt k acc = acc + ∑ i ∈ Finset.Ico k (k + cnt), padicValNat q (p % i)
  | 0, k, acc, _, _ => by simp [vpRemSum]
  | cnt + 1, k, acc, hk2, hle => by
      have : Fact q.Prime := ⟨hq⟩
      simp only [vpRemSum]
      have hrpos : 0 < p % k := by
        by_contra h0
        have hmod0 : p % k = 0 := by omega
        have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hmod0
        rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | h2 <;> omega
      have hrlt : p % k < q ^ 14 := by
        have : p % k < p := lt_trans (Nat.mod_lt p (by omega)) (by omega)
        have hq2 : 2 ^ 14 ≤ q ^ 14 := Nat.pow_le_pow_left hq.two_le 14
        omega
      have hterm : (if (p % k) % q == 0 then vpAux q 14 (p % k) else 0) = padicValNat q (p % k) := by
        split_ifs with hmod
        · exact vpAux_eq hq 14 (p % k) hrpos hrlt
        · have hnd : ¬ q ∣ p % k := fun hdvd => hmod (by simp [Nat.mod_eq_zero_of_dvd hdvd])
          exact (padicValNat.eq_zero_of_not_dvd hnd).symm
      have hadd : (if (p % k) % q == 0 then acc + vpAux q 14 (p % k) else acc) =
          acc + padicValNat q (p % k) := by
        rw [← hterm]; split_ifs <;> omega
      rw [hadd, vpRemSum_eq hp hq hp8 cnt (k + 1) _ (by omega) (by omega)]
      have hico : Finset.Ico k (k + (cnt + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + cnt)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      omega

private lemma A180491_ne_zero {p : ℕ} (hp : p.Prime) : OMA.S_oeis_a180493.A180491 p ≠ 0 := by
  unfold OMA.S_oeis_a180493.A180491
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  simp only [Finset.mem_Ico] at hk
  intro h0
  rcases hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega

private lemma padicValNat_finset_prod {q : ℕ} [Fact q.Prime] {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ k ∈ s, f k ≠ 0) :
    padicValNat q (∏ k ∈ s, f k) = ∑ k ∈ s, padicValNat q (f k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hfs : ∏ k ∈ s, f k ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk => hf k (Finset.mem_insert_of_mem hk)
      rw [padicValNat.mul hfa hfs, ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

private lemma padicValNat_A180491 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp8 : p ≤ 8000) :
    padicValNat q (OMA.S_oeis_a180493.A180491 p) =
    vpRemSum p q (p / 2 + 1 - 2) 2 0 + vpFact ((p - 1) / 2) q := by
  have : Fact q.Prime := ⟨hq⟩
  unfold OMA.S_oeis_a180493.A180491
  have hnz : ∀ k ∈ Finset.Ico 2 p, p % k ≠ 0 := by
    intro k hk h0
    simp only [Finset.mem_Ico] at hk
    rcases hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
  rw [padicValNat_finset_prod hnz]
  by_cases hp2 : p = 2
  · subst hp2; simp [vpRemSum, vpFact]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hmid : 2 ≤ p / 2 + 1 ∧ p / 2 + 1 ≤ p := by omega
  have hsplit : Finset.Ico 2 p = Finset.Ico 2 (p / 2 + 1) ∪ Finset.Ico (p / 2 + 1) p := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 2 (p / 2 + 1)) (Finset.Ico (p / 2 + 1) p) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ k ∈ Finset.Ico 2 (p / 2 + 1), padicValNat q (p % k) = vpRemSum p q (p / 2 + 1 - 2) 2 0 := by
    have h1 := vpRemSum_eq hp hq hp8 (p / 2 + 1 - 2) 2 0 (by omega) (by omega)
    have heq : 2 + (p / 2 + 1 - 2) = p / 2 + 1 := by omega
    rw [heq, Nat.zero_add] at h1
    exact h1.symm
  have hright : ∑ k ∈ Finset.Ico (p / 2 + 1) p, padicValNat q (p % k) = vpFact ((p - 1) / 2) q := by
    rw [vpFact_eq hq (by omega)]
    have hfac : ((p - 1) / 2).factorial = ∏ j ∈ Finset.Ico 1 ((p - 1) / 2 + 1), j := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; exact ⟨b - 1, by omega, by omega⟩
      · intro _ _; rfl
    rw [hfac, padicValNat_finset_prod (fun j hj => by simp only [Finset.mem_Ico] at hj; omega)]
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; exact ⟨p - j, by omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      have hmod : p % k = p - k := by
        have h1 : p % k = (p - k) % k := by
          conv_lhs => rw [show p = (p - k) + k by omega]
          exact Nat.add_mod_right (p - k) k
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
  rw [hleft, hright]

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
private def blk5 : List ℕ := [5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987]
set_option maxHeartbeats 1000000 in
private lemma blk5_ok : checkBlock 1000 5000 blk5 = true := by decide
private lemma blk5_len : blk5.length = 114 := by decide
private def blk6 : List ℕ := [6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997]
set_option maxHeartbeats 1000000 in
private lemma blk6_ok : checkBlock 1000 6000 blk6 = true := by decide
private lemma blk6_len : blk6.length = 117 := by decide
private def blk7 : List ℕ := [7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993]
set_option maxHeartbeats 1000000 in
private lemma blk7_ok : checkBlock 1000 7000 blk7 = true := by decide
private lemma blk7_len : blk7.length = 107 := by decide

private def primesAll : List ℕ := blk0 ++ (blk1 ++ (blk2 ++ (blk3 ++ (blk4 ++ (blk5 ++ (blk6 ++ (blk7)))))))
private lemma primesAll_len : primesAll.length = 1007 := by decide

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
  have hc5 : (669 : ℕ) = Nat.count Nat.Prime 5000 := by
    have := h4.1; rw [blk4_len] at this; simpa using this
  have h5 := checkBlock_spec 1000 5000 669 blk5 (by omega) hc5 blk5_ok
  have hc6 : (783 : ℕ) = Nat.count Nat.Prime 6000 := by
    have := h5.1; rw [blk5_len] at this; simpa using this
  have h6 := checkBlock_spec 1000 6000 783 blk6 (by omega) hc6 blk6_ok
  have hc7 : (900 : ℕ) = Nat.count Nat.Prime 7000 := by
    have := h6.1; rw [blk6_len] at this; simpa using this
  have h7 := checkBlock_spec 1000 7000 900 blk7 (by omega) hc7 blk7_ok
  intro k hk
  have hklt : k < 1007 := by rw [primesAll_len] at hk; exact hk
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
  by_cases hb4 : k < 669
  · rw [List.getElem_append_left (by rw [blk4_len]; omega)]
    have hres := h4.2 (k - 550) (by rw [blk4_len]; omega)
    have hidx : 550 + (k - 550) = k := by omega
    rw [hidx] at hres; exact hres
  rw [List.getElem_append_right (by rw [blk4_len]; omega)]
  simp only [blk4_len, Nat.sub_sub]
  by_cases hb5 : k < 783
  · rw [List.getElem_append_left (by rw [blk5_len]; omega)]
    have hres := h5.2 (k - 669) (by rw [blk5_len]; omega)
    have hidx : 669 + (k - 669) = k := by omega
    rw [hidx] at hres; exact hres
  rw [List.getElem_append_right (by rw [blk5_len]; omega)]
  simp only [blk5_len, Nat.sub_sub]
  by_cases hb6 : k < 900
  · rw [List.getElem_append_left (by rw [blk6_len]; omega)]
    have hres := h6.2 (k - 783) (by rw [blk6_len]; omega)
    have hidx : 783 + (k - 783) = k := by omega
    rw [hidx] at hres; exact hres
  rw [List.getElem_append_right (by rw [blk6_len]; omega)]
  simp only [blk6_len, Nat.sub_sub]
  have hres := h7.2 (k - 900) (by rw [blk7_len]; omega)
  have hidx : 900 + (k - 900) = k := by omega
  rw [hidx] at hres; exact hres

private def checkListedAll (p : ℕ) : Bool :=
  (List.range p).all fun q =>
    if isPrime8000 q then
      vpRemSum p q (p / 2 + 1 - 2) 2 0 + vpFact ((p - 1) / 2) q ≤ vpFact p q
    else true

private lemma checkListedAll_sound {p : ℕ} (hp : p.Prime) (hp8 : p ≤ 8000)
    (h : checkListedAll p = true) : OMA.S_oeis_a180493.A180491 p ∣ p.factorial := by
  rw [← Nat.factorization_le_iff_dvd (A180491_ne_zero hp) (Nat.factorial_ne_zero p)]
  intro q
  by_cases hqp : q.Prime
  · rw [Nat.factorization_def _ hqp, Nat.factorization_def _ hqp]
    by_cases hqlt : q < p
    · rw [padicValNat_A180491 hp hqp hp8, ← vpFact_eq hqp (by omega)]
      simp only [checkListedAll, List.all_eq_true] at h
      have h1 := h q (List.mem_range.mpr hqlt)
      have hqp_b : isPrime8000 q = true := (isPrime8000_iff (by omega)).mpr hqp
      rw [if_pos hqp_b] at h1
      exact of_decide_eq_true h1
    · have : Fact q.Prime := ⟨hqp⟩
      have hnd : ¬ q ∣ OMA.S_oeis_a180493.A180491 p := by
        unfold OMA.S_oeis_a180493.A180491
        intro hdvd
        obtain ⟨k, hk, hqk⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hdvd
        simp only [Finset.mem_Ico] at hk
        have hlt : p % k < p := lt_trans (Nat.mod_lt p (by omega)) (by omega)
        have hpos : 0 < p % k := by
          by_contra h0
          rcases hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero (by omega)) with h1 | h2 <;> omega
        have hle := Nat.le_of_dvd hpos hqk
        omega
      rw [padicValNat.eq_zero_of_not_dvd hnd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hqp]
    exact Nat.zero_le _

private def checkOne (n q : ℕ) : Bool :=
  decide (n - 1 < primesAll.length) &&
  let p := primesAll[n - 1]!
  decide (p ≤ 8000) &&
  if n ∈ OMA.S_oeis_a180493.listed then
    checkListedAll p
  else
    decide (q ≤ 8000) && isPrime8000 q &&
    decide (vpFact p q < vpRemSum p q (p / 2 + 1 - 2) 2 0 + vpFact ((p - 1) / 2) q)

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
    (i : ℕ) (hi : i < L.length) {n : ℕ} (hn : n0 + i = n) :
    OMA.S_oeis_a180493.A180491 (OMA.S_oeis_a180493.prime n) ∣ (OMA.S_oeis_a180493.prime n).factorial ↔
    n ∈ OMA.S_oeis_a180493.listed := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  unfold checkOne at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hnlt, hp8, hbody⟩ := h1
  have hpeq : primesAll[n - 1]! = OMA.S_oeis_a180493.prime n := by
    rw [getElem!_pos primesAll (n - 1) hnlt, primesAll_sound (n - 1) hnlt]; rfl
  have hp : (OMA.S_oeis_a180493.prime n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  rw [hpeq] at hp8 hbody
  by_cases hmem : n ∈ OMA.S_oeis_a180493.listed
  · rw [if_pos hmem] at hbody
    exact ⟨fun _ => hmem, fun _ => checkListedAll_sound hp hp8 hbody⟩
  · rw [if_neg hmem] at hbody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨⟨hq8, hqp_b⟩, hlt⟩ := hbody
    have hqp : L[i].Prime := (isPrime8000_iff hq8).mp hqp_b
    constructor
    · intro hdvd
      exfalso
      have hle : padicValNat L[i] (OMA.S_oeis_a180493.A180491 (OMA.S_oeis_a180493.prime n)) ≤
          padicValNat L[i] (OMA.S_oeis_a180493.prime n).factorial := by
        have hfac := (Nat.factorization_le_iff_dvd (A180491_ne_zero hp)
          (Nat.factorial_ne_zero _)).mpr hdvd L[i]
        rwa [Nat.factorization_def _ hqp, Nat.factorization_def _ hqp] at hfac
      rw [padicValNat_A180491 hp hqp hp8, ← vpFact_eq hqp (by omega)] at hle
      omega
    · intro h; exact absurd h hmem

private def ch0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 7, 11]
set_option maxHeartbeats 4000000 in
private lemma ok0 : checkChunk 1 ch0 = true := by decide
private lemma len0 : ch0.length = 32 := by decide
private def ch1 : List ℕ := [17, 13, 0, 7, 13, 0, 0, 0, 11, 13, 11, 13, 17, 7, 13, 7, 11, 13, 17, 19, 0, 11, 5, 11, 17, 19, 7, 17, 13, 13, 7, 11]
set_option maxHeartbeats 4000000 in
private lemma ok1 : checkChunk 33 ch1 = true := by decide
private lemma len1 : ch1.length = 32 := by decide
private def ch2 : List ℕ := [13, 17, 19, 7, 11, 13, 17, 23, 7, 13, 19, 23, 29, 13, 11, 19, 23, 61, 11, 13, 7, 11, 17, 7, 11, 13, 11, 17, 7, 11, 19, 23]
set_option maxHeartbeats 4000000 in
private lemma ok2 : checkChunk 65 ch2 = true := by decide
private lemma len2 : ch2.length = 32 := by decide
private def ch3 : List ℕ := [5, 17, 13, 13, 7, 17, 23, 29, 11, 17, 11, 13, 11, 13, 7, 13, 17, 7, 31, 11, 13, 17, 13, 19, 13, 13, 17, 11, 19, 17, 7, 17]
set_option maxHeartbeats 4000000 in
private lemma ok3 : checkChunk 97 ch3 = true := by decide
private lemma len3 : ch3.length = 32 := by decide
private def ch4 : List ℕ := [7, 13, 19, 23, 23, 37, 41, 13, 17, 7, 17, 17, 11, 29, 13, 11, 13, 11, 13, 17, 19, 23, 13, 17, 19, 23, 7, 11, 19, 17, 13, 17]
set_option maxHeartbeats 4000000 in
private lemma ok4 : checkChunk 129 ch4 = true := by decide
private lemma len4 : ch4.length = 32 := by decide
private def ch5 : List ℕ := [11, 17, 7, 11, 17, 23, 11, 7, 19, 23, 11, 13, 11, 13, 13, 13, 11, 11, 13, 13, 7, 11, 13, 17, 11, 17, 13, 23, 29, 11, 13, 11]
set_option maxHeartbeats 4000000 in
private lemma ok5 : checkChunk 161 ch5 = true := by decide
private lemma len5 : ch5.length = 32 := by decide
private def ch6 : List ℕ := [11, 11, 17, 17, 13, 13, 17, 23, 13, 31, 13, 7, 11, 17, 19, 23, 29, 11, 37, 41, 31, 11, 19, 61, 7, 11, 17, 13, 13, 7, 17, 19]
set_option maxHeartbeats 4000000 in
private lemma ok6 : checkChunk 193 ch6 = true := by decide
private lemma len6 : ch6.length = 32 := by decide
private def ch7 : List ℕ := [23, 29, 29, 11, 7, 11, 13, 19, 31, 11, 13, 31, 7, 17, 23, 11, 11, 19, 13, 29, 13, 19, 7, 11, 13, 19, 11, 17, 11, 13, 13, 19]
set_option maxHeartbeats 4000000 in
private lemma ok7 : checkChunk 225 ch7 = true := by decide
private lemma len7 : ch7.length = 32 := by decide
private def ch8 : List ℕ := [37, 7, 17, 19, 13, 11, 13, 13, 17, 19, 29, 11, 7, 17, 13, 19, 13, 19, 13, 19, 23, 7, 19, 11, 19, 7, 11, 13, 19, 11, 13, 17]
set_option maxHeartbeats 4000000 in
private lemma ok8 : checkChunk 257 ch8 = true := by decide
private lemma len8 : ch8.length = 32 := by decide
private def ch9 : List ℕ := [23, 13, 11, 17, 13, 11, 13, 17, 13, 23, 19, 7, 13, 13, 19, 23, 11, 17, 11, 13, 11, 13, 23, 17, 11, 13, 17, 19, 19, 11, 13, 17]
set_option maxHeartbeats 4000000 in
private lemma ok9 : checkChunk 289 ch9 = true := by decide
private lemma len9 : ch9.length = 32 := by decide
private def ch10 : List ℕ := [19, 29, 29, 31, 11, 11, 17, 19, 23, 13, 13, 37, 13, 23, 11, 23, 19, 23, 13, 19, 13, 17, 13, 23, 23, 17, 19, 37, 11, 17, 19, 37]
set_option maxHeartbeats 4000000 in
private lemma ok10 : checkChunk 321 ch10 = true := by decide
private lemma len10 : ch10.length = 32 := by decide
private def ch11 : List ℕ := [29, 23, 13, 17, 19, 11, 17, 23, 17, 11, 11, 11, 19, 29, 13, 19, 13, 11, 19, 23, 29, 31, 29, 19, 17, 13, 17, 13, 17, 17, 43, 11]
set_option maxHeartbeats 4000000 in
private lemma ok11 : checkChunk 353 ch11 = true := by decide
private lemma len11 : ch11.length = 32 := by decide
private def ch12 : List ℕ := [13, 17, 19, 13, 19, 23, 29, 29, 11, 19, 11, 11, 19, 17, 11, 11, 13, 17, 23, 17, 17, 19, 37, 17, 19, 11, 13, 17, 31, 19, 17, 11]
set_option maxHeartbeats 4000000 in
private lemma ok12 : checkChunk 385 ch12 = true := by decide
private lemma len12 : ch12.length = 32 := by decide
private def ch13 : List ℕ := [23, 7, 17, 23, 29, 17, 23, 41, 13, 17, 23, 17, 19, 17, 11, 11, 11, 23, 13, 17, 13, 37, 31, 13, 23, 17, 29, 19, 13, 17, 13, 17]
set_option maxHeartbeats 4000000 in
private lemma ok13 : checkChunk 417 ch13 = true := by decide
private lemma len13 : ch13.length = 32 := by decide
private def ch14 : List ℕ := [19, 13, 19, 23, 11, 17, 17, 23, 13, 11, 13, 17, 19, 23, 23, 37, 31, 13, 13, 11, 17, 19, 13, 47, 29, 11, 11, 13, 23, 31, 19, 13]
set_option maxHeartbeats 4000000 in
private lemma ok14 : checkChunk 449 ch14 = true := by decide
private lemma len14 : ch14.length = 32 := by decide
private def ch15 : List ℕ := [13, 17, 13, 17, 31, 11, 13, 11, 17, 11, 13, 17, 19, 23, 11, 13, 19, 23, 23, 19, 11, 13, 13, 19, 13, 17, 23, 19, 19, 13, 11, 23]
set_option maxHeartbeats 4000000 in
private lemma ok15 : checkChunk 481 ch15 = true := by decide
private lemma len15 : ch15.length = 32 := by decide
private def ch16 : List ℕ := [13, 23, 11, 17, 29, 13, 23, 29, 13, 13, 17, 23, 17, 17, 13, 17, 23, 13, 23, 11, 31, 11, 13, 23, 13, 17, 13, 19, 23, 17, 13, 23]
set_option maxHeartbeats 4000000 in
private lemma ok16 : checkChunk 513 ch16 = true := by decide
private lemma len16 : ch16.length = 32 := by decide
private def ch17 : List ℕ := [17, 11, 23, 41, 19, 29, 11, 13, 17, 23, 23, 17, 31, 17, 19, 31, 23, 29, 11, 13, 19, 11, 19, 13, 17, 23, 13, 17, 19, 17, 19, 11]
set_option maxHeartbeats 4000000 in
private lemma ok17 : checkChunk 545 ch17 = true := by decide
private lemma len17 : ch17.length = 32 := by decide
private def ch18 : List ℕ := [17, 19, 17, 19, 17, 19, 23, 29, 13, 23, 13, 41, 41, 13, 7, 17, 19, 29, 17, 17, 53, 17, 17, 17, 11, 13, 13, 19, 23, 17, 11, 41]
set_option maxHeartbeats 4000000 in
private lemma ok18 : checkChunk 577 ch18 = true := by decide
private lemma len18 : ch18.length = 32 := by decide
private def ch19 : List ℕ := [19, 13, 19, 13, 17, 19, 23, 11, 13, 53, 31, 23, 31, 37, 13, 13, 17, 19, 23, 29, 31, 13, 13, 29, 17, 11, 23, 17, 19, 17, 29, 47]
set_option maxHeartbeats 4000000 in
private lemma ok19 : checkChunk 609 ch19 = true := by decide
private lemma len19 : ch19.length = 32 := by decide
private def ch20 : List ℕ := [17, 23, 17, 19, 19, 29, 13, 13, 17, 31, 31, 11, 13, 17, 31, 13, 19, 11, 19, 17, 23, 11, 17, 17, 13, 23, 19, 13, 7, 43, 17, 19]
set_option maxHeartbeats 4000000 in
private lemma ok20 : checkChunk 641 ch20 = true := by decide
private lemma len20 : ch20.length = 32 := by decide
private def ch21 : List ℕ := [23, 23, 17, 11, 19, 17, 41, 47, 29, 13, 19, 13, 19, 17, 23, 19, 19, 19, 23, 13, 13, 19, 23, 13, 17, 11, 23, 29, 17, 17, 11, 17]
set_option maxHeartbeats 4000000 in
private lemma ok21 : checkChunk 673 ch21 = true := by decide
private lemma len21 : ch21.length = 32 := by decide
private def ch22 : List ℕ := [19, 29, 19, 23, 23, 11, 17, 17, 31, 13, 17, 19, 19, 19, 17, 31, 13, 11, 17, 17, 11, 29, 29, 19, 19, 11, 19, 11, 13, 19, 13, 23]
set_option maxHeartbeats 4000000 in
private lemma ok22 : checkChunk 705 ch22 = true := by decide
private lemma len22 : ch22.length = 32 := by decide
private def ch23 : List ℕ := [11, 23, 23, 23, 13, 19, 23, 29, 17, 19, 23, 13, 13, 17, 17, 11, 17, 17, 29, 23, 29, 19, 23, 19, 41, 11, 17, 13, 13, 31, 19, 17]
set_option maxHeartbeats 4000000 in
private lemma ok23 : checkChunk 737 ch23 = true := by decide
private lemma len23 : ch23.length = 32 := by decide
private def ch24 : List ℕ := [19, 19, 11, 17, 13, 23, 11, 17, 23, 19, 47, 23, 13, 29, 37, 31, 11, 23, 17, 13, 31, 47, 19, 19, 31, 13, 19, 11, 13, 19, 11, 13]
set_option maxHeartbeats 4000000 in
private lemma ok24 : checkChunk 769 ch24 = true := by decide
private lemma len24 : ch24.length = 32 := by decide
private def ch25 : List ℕ := [23, 19, 19, 13, 37, 37, 41, 11, 13, 11, 13, 31, 17, 23, 29, 31, 37, 23, 29, 29, 11, 17, 23, 29, 29, 19, 17, 23, 37, 19, 13, 43]
set_option maxHeartbeats 4000000 in
private lemma ok25 : checkChunk 801 ch25 = true := by decide
private lemma len25 : ch25.length = 32 := by decide
private def ch26 : List ℕ := [17, 13, 11, 19, 17, 19, 17, 23, 31, 11, 11, 17, 19, 17, 17, 11, 17, 19, 43, 29, 43, 11, 19, 13, 23, 17, 19, 13, 13, 23, 19, 37]
set_option maxHeartbeats 4000000 in
private lemma ok26 : checkChunk 833 ch26 = true := by decide
private lemma len26 : ch26.length = 32 := by decide
private def ch27 : List ℕ := [43, 13, 19, 13, 17, 29, 31, 17, 13, 23, 13, 19, 19, 23, 13, 13, 11, 17, 19, 23, 11, 19, 59, 19, 11, 17, 17, 13, 23, 19, 31, 11]
set_option maxHeartbeats 4000000 in
private lemma ok27 : checkChunk 865 ch27 = true := by decide
private lemma len27 : ch27.length = 32 := by decide
private def ch28 : List ℕ := [17, 23, 31, 31, 29, 47, 19, 31, 19, 23, 17, 13, 23, 19, 29, 23, 23, 19, 11, 19, 37, 43, 11, 31, 11, 13, 17, 29, 29, 19, 23, 29]
set_option maxHeartbeats 4000000 in
private lemma ok28 : checkChunk 897 ch28 = true := by decide
private lemma len28 : ch28.length = 32 := by decide
private def ch29 : List ℕ := [23, 17, 11, 13, 31, 11, 19, 17, 19, 19, 13, 19, 17, 23, 11, 17, 19, 19, 11, 29, 13, 11, 19, 29, 41, 29, 13, 17, 23, 23, 53, 17]
set_option maxHeartbeats 4000000 in
private lemma ok29 : checkChunk 929 ch29 = true := by decide
private lemma len29 : ch29.length = 32 := by decide
private def ch30 : List ℕ := [13, 17, 23, 23, 29, 13, 17, 19, 23, 43, 13, 13, 17, 11, 31, 11, 19, 23, 17, 19, 47, 13, 13, 29, 19, 13, 17, 17, 11, 17, 29, 13]
set_option maxHeartbeats 4000000 in
private lemma ok30 : checkChunk 961 ch30 = true := by decide
private lemma len30 : ch30.length = 32 := by decide
private def ch31 : List ℕ := [13, 19, 11, 13, 29, 29, 19, 23]
set_option maxHeartbeats 4000000 in
private lemma ok31 : checkChunk 993 ch31 = true := by decide
private lemma len31 : ch31.length = 8 := by decide

theorem h1 : OMA.R_oeis_a180493_R1.H1 := by
  intro n h1' h1000
  have hq : (n - 1) / 32 < 32 := by omega
  generalize hk : (n - 1) / 32 = k at hq
  interval_cases k
  · exact solve_chunk 1 ch0 ok0 (n - 1) (by rw [len0]; omega) (by omega)
  · exact solve_chunk 33 ch1 ok1 (n - 33) (by rw [len1]; omega) (by omega)
  · exact solve_chunk 65 ch2 ok2 (n - 65) (by rw [len2]; omega) (by omega)
  · exact solve_chunk 97 ch3 ok3 (n - 97) (by rw [len3]; omega) (by omega)
  · exact solve_chunk 129 ch4 ok4 (n - 129) (by rw [len4]; omega) (by omega)
  · exact solve_chunk 161 ch5 ok5 (n - 161) (by rw [len5]; omega) (by omega)
  · exact solve_chunk 193 ch6 ok6 (n - 193) (by rw [len6]; omega) (by omega)
  · exact solve_chunk 225 ch7 ok7 (n - 225) (by rw [len7]; omega) (by omega)
  · exact solve_chunk 257 ch8 ok8 (n - 257) (by rw [len8]; omega) (by omega)
  · exact solve_chunk 289 ch9 ok9 (n - 289) (by rw [len9]; omega) (by omega)
  · exact solve_chunk 321 ch10 ok10 (n - 321) (by rw [len10]; omega) (by omega)
  · exact solve_chunk 353 ch11 ok11 (n - 353) (by rw [len11]; omega) (by omega)
  · exact solve_chunk 385 ch12 ok12 (n - 385) (by rw [len12]; omega) (by omega)
  · exact solve_chunk 417 ch13 ok13 (n - 417) (by rw [len13]; omega) (by omega)
  · exact solve_chunk 449 ch14 ok14 (n - 449) (by rw [len14]; omega) (by omega)
  · exact solve_chunk 481 ch15 ok15 (n - 481) (by rw [len15]; omega) (by omega)
  · exact solve_chunk 513 ch16 ok16 (n - 513) (by rw [len16]; omega) (by omega)
  · exact solve_chunk 545 ch17 ok17 (n - 545) (by rw [len17]; omega) (by omega)
  · exact solve_chunk 577 ch18 ok18 (n - 577) (by rw [len18]; omega) (by omega)
  · exact solve_chunk 609 ch19 ok19 (n - 609) (by rw [len19]; omega) (by omega)
  · exact solve_chunk 641 ch20 ok20 (n - 641) (by rw [len20]; omega) (by omega)
  · exact solve_chunk 673 ch21 ok21 (n - 673) (by rw [len21]; omega) (by omega)
  · exact solve_chunk 705 ch22 ok22 (n - 705) (by rw [len22]; omega) (by omega)
  · exact solve_chunk 737 ch23 ok23 (n - 737) (by rw [len23]; omega) (by omega)
  · exact solve_chunk 769 ch24 ok24 (n - 769) (by rw [len24]; omega) (by omega)
  · exact solve_chunk 801 ch25 ok25 (n - 801) (by rw [len25]; omega) (by omega)
  · exact solve_chunk 833 ch26 ok26 (n - 833) (by rw [len26]; omega) (by omega)
  · exact solve_chunk 865 ch27 ok27 (n - 865) (by rw [len27]; omega) (by omega)
  · exact solve_chunk 897 ch28 ok28 (n - 897) (by rw [len28]; omega) (by omega)
  · exact solve_chunk 929 ch29 ok29 (n - 929) (by rw [len29]; omega) (by omega)
  · exact solve_chunk 961 ch30 ok30 (n - 961) (by rw [len30]; omega) (by omega)
  · exact solve_chunk 993 ch31 ok31 (n - 993) (by rw [len31]; omega) (by omega)

end OeisA180493R1H1

theorem OMA.solution : OMA.R_oeis_a180493_R1.H1 := OeisA180493R1H1.h1
