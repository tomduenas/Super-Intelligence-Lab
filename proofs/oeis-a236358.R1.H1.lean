import OMAReductions.R_oeis_a236358_R1

namespace OeisA236358R1H1

set_option maxRecDepth 4000

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, mod, acc =>
      if exp = 0 then acc
      else powModAux fuel ((base * base) % mod) (exp / 2) mod
             (if exp % 2 = 1 then (acc * base) % mod else acc)

private lemma powModAux_eq : ∀ (fuel base exp mod acc : ℕ),
    exp < 2 ^ fuel → acc < mod →
    powModAux fuel base exp mod acc = (acc * base ^ exp) % mod
  | 0, _, exp, _, acc, hexp, hacc => by
      have h0 : exp = 0 := by omega
      subst h0; simp [powModAux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, base, exp, mod, acc, hexp, hacc => by
      unfold powModAux
      split_ifs with h0 hodd
      · subst h0; simp [Nat.mod_eq_of_lt hacc]
      · have hmod : 0 < mod := by omega
        have hdiv : exp / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        rw [powModAux_eq fuel _ (exp / 2) mod _ hdiv (Nat.mod_lt _ hmod)]
        have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
        calc (acc * base % mod * ((base * base % mod) ^ (exp / 2))) % mod
            = (acc * base * (base * base) ^ (exp / 2)) % mod := by simp [Nat.mul_mod, Nat.pow_mod]
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % mod := by congr 1; rw [pow_succ, pow_mul, sq]; ring
          _ = (acc * base ^ exp) % mod := by rw [← hexp_eq]
      · have hmod : 0 < mod := by omega
        have hdiv : exp / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        rw [powModAux_eq fuel _ (exp / 2) mod _ hdiv hacc]
        have hexp_eq : exp = 2 * (exp / 2) := by omega
        calc (acc * ((base * base % mod) ^ (exp / 2))) % mod
            = (acc * (base * base) ^ (exp / 2)) % mod := by simp [Nat.mul_mod, Nat.pow_mod]
          _ = (acc * base ^ (2 * (exp / 2))) % mod := by congr 1; rw [pow_mul, sq]
          _ = (acc * base ^ exp) % mod := by rw [← hexp_eq]

/-- Pocklington test specialized to P = 2 * 3 ^ m + 1 (m ≥ 2). -/
private lemma prime_two_mul_three_pow {m a : ℕ} (hm : 2 ≤ m)
    (hfuel : 2 * 3 ^ m < 2 ^ 120)
    (hpow1 : powModAux 120 a (2 * 3 ^ m) (2 * 3 ^ m + 1) 1 = 1)
    (hgcd : let y := powModAux 120 a (2 * 3 ^ (m - 1)) (2 * 3 ^ m + 1) 1
            1 ≤ y ∧ Nat.gcd (y - 1) (2 * 3 ^ m + 1) = 1) :
    (2 * 3 ^ m + 1).Prime := by
  set P := 2 * 3 ^ m + 1
  have h3m_ge : 9 ≤ 3 ^ m := by
    have : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
    simpa using this
  have hP3 : 3 ≤ P := by omega
  have hsq3 : P < 3 ^ m * 3 ^ m := by dsimp [P]; nlinarith
  have hmod1 : a ^ (2 * 3 ^ m) % P = 1 := by
    have := powModAux_eq 120 a (2 * 3 ^ m) P 1 hfuel (by omega)
    simpa [hpow1] using this.symm
  have hfuel2 : 2 * 3 ^ (m - 1) < 2 ^ 120 := by
    have : 3 ^ (m - 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hmod2 : a ^ (2 * 3 ^ (m - 1)) % P = powModAux 120 a (2 * 3 ^ (m - 1)) P 1 := by
    have := powModAux_eq 120 a (2 * 3 ^ (m - 1)) P 1 hfuel2 (by omega)
    simpa using this.symm
  by_contra hnp
  let r := P.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrP : r ∣ P := Nat.minFac_dvd P
  have hrsq : r * r ≤ P := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hrlt : r < 3 ^ m := by
    by_contra hge; push Not at hge
    have := Nat.mul_le_mul hge hge; omega
  have : Fact r.Prime := ⟨hr⟩
  have ha_full : (a : ZMod r) ^ (2 * 3 ^ m) = 1 := by
    have hpos : 1 ≤ a ^ (2 * 3 ^ m) := by
      by_contra h0; push Not at h0
      have : a ^ (2 * 3 ^ m) = 0 := by omega
      rw [this, Nat.zero_mod] at hmod1; omega
    have h1 : r ∣ a ^ (2 * 3 ^ m) - 1 := by
      have hP_dvd : P ∣ a ^ (2 * 3 ^ m) - 1 := by
        have hdm := Nat.div_add_mod (a ^ (2 * 3 ^ m)) P
        rw [hmod1] at hdm
        exact ⟨a ^ (2 * 3 ^ m) / P, by omega⟩
      exact dvd_trans hrP hP_dvd
    have h2 : ((a ^ (2 * 3 ^ m) - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one] at h2
    exact sub_eq_zero.mp h2
  have ha0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at ha_full
    exact zero_ne_one ha_full
  let u : (ZMod r)ˣ := Units.mk0 (a : ZMod r) ha0
  have hu_full : u ^ (2 * 3 ^ m) = 1 := by ext; simpa [u] using ha_full
  have hu_ne : u ^ (2 * 3 ^ (m - 1)) ≠ 1 := by
    intro heq
    have hval : (a : ZMod r) ^ (2 * 3 ^ (m - 1)) = 1 := by simpa [u] using congrArg Units.val heq
    set y := powModAux 120 a (2 * 3 ^ (m - 1)) P 1
    have hy_eq : (y : ZMod r) = 1 := by
      have hle : y ≤ a ^ (2 * 3 ^ (m - 1)) := by rw [← hmod2]; exact Nat.mod_le _ _
      have hdiv : r ∣ a ^ (2 * 3 ^ (m - 1)) - y := by
        have hP_dvd : P ∣ a ^ (2 * 3 ^ (m - 1)) - y := by
          have hdm := Nat.div_add_mod (a ^ (2 * 3 ^ (m - 1))) P
          rw [hmod2] at hdm
          exact ⟨a ^ (2 * 3 ^ (m - 1)) / P, by omega⟩
        exact dvd_trans hrP hP_dvd
      have hc : ((a ^ (2 * 3 ^ (m - 1)) - y : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      rw [Nat.cast_sub hle, Nat.cast_pow] at hc
      exact (sub_eq_zero.mp hc).symm.trans hval
    have hsub : ((y - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub hgcd.1, hy_eq, Nat.cast_one, sub_self]
    have hrdvd : r ∣ y - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hrgcd : r ∣ Nat.gcd (y - 1) P := Nat.dvd_gcd hrdvd hrP
    rw [hgcd.2] at hrgcd
    exact hr.not_dvd_one hrgcd
  have hd_dvd : orderOf u ∣ 2 * 3 ^ m := orderOf_dvd_of_pow_eq_one hu_full
  have hd_ndvd : ¬ (orderOf u ∣ 2 * 3 ^ (m - 1)) := fun h => hu_ne (orderOf_dvd_iff_pow_eq_one.mp h)
  have hd_pos : 0 < orderOf u := orderOf_pos u
  have h3m_dvd : 3 ^ m ∣ orderOf u := by
    have hpadic : (orderOf u).factorization 3 ≥ m := by
      by_contra hlt; push Not at hlt
      apply hd_ndvd
      rw [← Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity)]
      intro q
      by_cases hq3 : q = 3
      · subst hq3
        rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
        omega
      · have hle_all := (Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity)).mpr hd_dvd q
        rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_of_ne hq3, add_zero] at hle_all
        rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_of_ne hq3, add_zero]
        exact hle_all
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hd_pos.ne').mpr hpadic
  have hd_lag : orderOf u ∣ r - 1 := by
    have hcard : Fintype.card (ZMod r)ˣ = r - 1 := ZMod.card_units r
    simpa [hcard] using orderOf_dvd_card (x := u)
  have hle : 3 ^ m ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) (dvd_trans h3m_dvd hd_lag)
  omega

private def goodM : List ℕ := [2, 4, 5, 6, 9, 16, 17, 30, 54, 57, 60, 65]

private lemma goodM_prime {m : ℕ} (hm : m ∈ goodM) : (2 * 3 ^ m + 1).Prime := by
  simp only [goodM, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_two_mul_three_pow (m := 2) (a := 2) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 4) (a := 2) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 5) (a := 2) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 6) (a := 3) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 9) (a := 3) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 16) (a := 2) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 17) (a := 5) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 30) (a := 3) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 54) (a := 3) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 57) (a := 3) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 60) (a := 3) (by decide) (by decide) (by decide) (by decide)
  · exact prime_two_mul_three_pow (m := 65) (a := 2) (by decide) (by decide) (by decide) (by decide)

private def checkOne (n k : ℕ) : Bool :=
  let s := 6 * Nat.totient k + Nat.totient (n - k)
  decide (0 < k) && decide (k < n) && decide (s % 12 = 0) && goodM.any (· == s / 12)

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n0, k :: rest => checkOne n0 k && checkChunk (n0 + 1) rest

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

private lemma solve_chunk (n0 : ℕ) (L : List ℕ) (hok : checkChunk n0 L = true)
    (i : ℕ) (hi : i < L.length) {n : ℕ} (hn : n0 + i = n) :
    0 < OMA.S_oeis_a236358.a n := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨hk0, hkn⟩, hmod⟩, m, hm, hmeq⟩ := h1
  have hP : OMA.S_oeis_a236358.P n L[i] :=
    ⟨hk0, hkn, Nat.dvd_of_mod_eq_zero hmod, hmeq ▸ goodM_prime hm⟩
  have hfin : {t : ℕ | OMA.S_oeis_a236358.P n t}.Finite :=
    (Set.finite_lt_nat n).subset (fun _ ht => ht.2.1)
  exact (Set.ncard_pos hfin).mpr ⟨L[i], hP⟩

private def ch0 : List ℕ := [6, 1, 2, 4, 3, 4, 7, 6, 7, 15, 9, 17, 1, 2, 4, 5, 6, 1, 2, 4, 8, 6, 7, 1, 2, 7, 8, 9, 1, 2, 5, 16, 7, 3, 4, 5, 6, 3, 4, 3, 4, 1, 2, 5, 6, 9, 8, 18, 5, 11, 3, 4, 3, 3, 4, 1, 2, 8, 7, 8, 1, 2, 5, 12, 7, 8, 9, 10, 5, 3, 4, 7, 1, 2, 4, 3, 4, 1, 2, 16, 3, 3, 4, 5, 3, 4, 5, 6, 3, 4, 3, 4, 5, 6, 7, 3, 4, 7, 3, 4, 3, 4, 3, 4, 5, 6, 3, 4, 1, 2, 8, 8, 10, 10, 11, 7, 3, 4, 5, 6, 3, 4, 5, 6, 11, 5, 7, 10]
set_option maxHeartbeats 2000000 in
private lemma ok0 : checkChunk 27 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [7, 3, 3, 4, 3, 4, 5, 6, 1, 2, 32, 9, 11, 12, 15, 16, 3, 4, 5, 6, 18, 7, 5, 9, 11, 8, 24, 10, 3, 3, 4, 5, 6, 8, 3, 4, 9, 6, 12, 46, 39, 3, 3, 3, 4, 1, 2, 4, 28, 6, 20, 10, 1, 2, 23, 7, 3, 3, 3, 4, 5, 6, 8, 8, 10, 3, 4, 5, 6, 3, 4, 32, 3, 4, 7, 6, 9, 22, 18, 15, 7, 14, 9, 13, 20, 18, 3, 4, 9, 6, 23, 9, 25, 14, 30, 5, 14, 7, 8, 9, 10, 32, 12, 34, 7, 44, 9, 38, 3, 4, 21, 5, 30, 7, 8, 9, 10, 28, 12, 26, 14, 28, 7, 40, 9, 36, 13, 3]
set_option maxHeartbeats 2000000 in
private lemma ok1 : checkChunk 155 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [3, 4, 6, 6, 8, 15, 10, 22, 3, 4, 20, 3, 4, 11, 6, 32, 5, 3, 4, 5, 6, 10, 8, 12, 10, 16, 3, 4, 15, 6, 19, 22, 3, 4, 65, 6, 15, 16, 7, 30, 7, 20, 9, 11, 33, 14, 15, 14, 15, 16, 11, 18, 13, 13, 22, 24, 3, 4, 17, 5, 21, 21, 7, 30, 9, 26, 5, 25, 7, 3, 4, 10, 6, 12, 69, 14, 17, 3, 4, 18, 3, 4, 3, 4, 5, 6, 34, 8, 21, 10, 49, 12, 11, 26, 17, 13, 13, 16, 11, 5, 48, 20, 8, 15, 10, 24, 3, 4, 3, 4, 3, 4, 15, 6, 5, 26, 1, 2, 9, 10, 52, 12, 55, 14, 17, 27, 13, 15]
set_option maxHeartbeats 2000000 in
private lemma ok2 : checkChunk 283 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [5, 34, 7, 8, 9, 3, 4, 12, 3, 4, 3, 4, 3, 4, 11, 6, 13, 10, 44, 12, 109, 36, 63, 35, 5, 22, 3, 4, 5, 6, 54, 8, 11, 10, 3, 4, 15, 6, 11, 36, 3, 4, 15, 6, 11, 24, 51, 20, 15, 16, 56, 24, 13, 11, 31, 22, 11, 13, 37, 37, 15, 13, 44, 30, 13, 20, 29, 22, 3, 4, 7, 6, 9, 16, 26, 15, 16, 14, 15, 16, 20, 15, 16, 20, 5, 7, 7, 8, 9, 10, 24, 12, 14, 14, 29, 58, 18, 18, 44, 80, 104, 43, 25, 73, 11, 61, 34, 37, 15, 7, 5, 9, 3, 4, 9, 6, 5, 12, 7, 8, 9, 10, 39, 3, 4, 14, 6, 50]
set_option maxHeartbeats 2000000 in
private lemma ok3 : checkChunk 411 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [44, 18, 37, 69, 60, 63, 50, 38, 111, 37, 29, 25, 11, 67, 17, 43, 15, 16, 11, 33, 83, 19, 3, 4, 3, 4, 89, 6, 35, 10, 44, 12, 39, 31, 51, 7, 50, 9, 37, 58, 3, 4, 11, 6, 28, 31, 3, 4, 76, 6, 29, 13, 36, 22, 5, 24, 7, 8, 3, 4, 5, 6, 97, 8, 26, 10, 13, 12, 33, 19, 63, 26, 26, 28, 21, 5, 3, 4, 8, 6, 10, 7, 12, 9, 72, 35, 24, 13, 3, 4, 21, 6, 18, 19, 56, 21, 25, 28, 78, 40, 26, 27, 11, 13, 15, 1, 2, 16, 15, 16, 33, 5, 38, 20, 8, 24, 10, 24, 12, 30, 7, 30, 9, 30, 59, 35, 36, 5]
set_option maxHeartbeats 2000000 in
private lemma ok4 : checkChunk 539 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [21, 31, 8, 18, 10, 11, 12, 28, 3, 3, 4, 6, 5, 45, 52, 8, 22, 10, 56, 12, 16, 15, 16, 102, 15, 13, 5, 5, 24, 8, 8, 10, 10, 11, 3, 4, 30, 6, 26, 17, 28, 43, 72, 7, 22, 3, 4, 35, 6, 13, 3, 4, 35, 6, 8, 13, 3, 4, 12, 6, 20, 7, 26, 9, 24, 25, 33, 3, 4, 52, 6, 25, 18, 5, 13, 5, 8, 29, 8, 15, 10, 11, 12, 19, 20, 3, 4, 26, 6, 26, 15, 16, 5, 49, 21, 5, 25, 10, 8, 12, 10, 28, 12, 7, 16, 3, 4, 63, 6, 13, 10, 37, 12, 25, 18, 42, 3, 4, 30, 6, 50, 28, 5, 5, 16, 8, 8, 3]
set_option maxHeartbeats 2000000 in
private lemma ok5 : checkChunk 667 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [4, 11, 6, 51, 24, 25, 22, 17, 33, 11, 15, 15, 16, 33, 29, 19, 20, 38, 59, 11, 22, 54, 5, 27, 34, 8, 17, 5, 83, 9, 8, 25, 10, 13, 3, 4, 91, 6, 18, 33, 52, 3, 4, 23, 6, 27, 26, 50, 3, 4, 17, 6, 73, 15, 16, 5, 36, 5, 8, 23, 8, 11, 10, 11, 12, 27, 46, 17, 30, 27, 5, 56, 22, 8, 22, 10, 38, 12, 55, 25, 38, 39, 13, 41, 34, 33, 80, 33, 25, 65, 21, 13, 54, 60, 13, 15, 16, 19, 44, 5, 20, 134, 8, 43, 10, 25, 12, 26, 37, 28, 30, 31, 70, 33, 21, 19, 38, 36, 53, 26, 42, 11, 11, 27, 44, 38, 49, 25]
set_option maxHeartbeats 2000000 in
private lemma ok6 : checkChunk 795 ch6 = true := by decide
private lemma len6 : ch6.length = 128 := by decide
private def ch7 : List ℕ := [13, 15, 13, 35, 22, 7, 20, 9, 13, 41, 21, 7, 14, 5, 61, 26, 8, 13, 10, 21, 12, 5, 18, 19, 8, 21, 10, 11, 12, 42, 26, 27, 25, 17, 15, 16, 38, 42, 22, 20, 15, 16, 38, 3, 4, 3, 4, 16, 6, 24, 34, 20, 54, 92, 67, 15, 7, 50, 9, 13, 17, 30, 5, 14, 9, 7, 77, 9, 73, 12, 29, 13, 14, 18, 28, 5, 18, 34]
set_option maxHeartbeats 2000000 in
private lemma ok7 : checkChunk 923 ch7 = true := by decide
private lemma len7 : ch7.length = 78 := by decide

lemma solve_all {n : ℕ} (h26 : 26 < n) (h1000 : n ≤ 1000) : 0 < OMA.S_oeis_a236358.a n := by
  have hq : (n - 27) / 128 < 8 := by omega
  generalize hk : (n - 27) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 27 ch0 ok0 (n - 27) (by rw [len0]; omega) (by omega)
  · exact solve_chunk 155 ch1 ok1 (n - 155) (by rw [len1]; omega) (by omega)
  · exact solve_chunk 283 ch2 ok2 (n - 283) (by rw [len2]; omega) (by omega)
  · exact solve_chunk 411 ch3 ok3 (n - 411) (by rw [len3]; omega) (by omega)
  · exact solve_chunk 539 ch4 ok4 (n - 539) (by rw [len4]; omega) (by omega)
  · exact solve_chunk 667 ch5 ok5 (n - 667) (by rw [len5]; omega) (by omega)
  · exact solve_chunk 795 ch6 ok6 (n - 795) (by rw [len6]; omega) (by omega)
  · exact solve_chunk 923 ch7 ok7 (n - 923) (by rw [len7]; omega) (by omega)

end OeisA236358R1H1

theorem OMA.solution : OMA.R_oeis_a236358_R1.H1 := fun _ h26 h1000 =>
  OeisA236358R1H1.solve_all h26 h1000
