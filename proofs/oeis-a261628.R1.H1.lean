import OMAReductions.R_oeis_a261628_R1

namespace OeisA261628R1H1

set_option maxRecDepth 2000

private def sp59 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private def isPrime3600 (n : ℕ) : Bool :=
  2 ≤ n && sp59.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime3600_sound {n : ℕ} (hn : n ≤ 3599) (h : isPrime3600 n = true) : n.Prime := by
  simp only [isPrime3600, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ 59 := by nlinarith
  have hmem : n.minFac ∈ sp59 := by
    have hall : ∀ q ∈ Finset.range 60, q.Prime → q ∈ sp59 := by decide
    exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
  rcases h.2 n.minFac hmem with hnot | hmod
  · exact hnot hsq
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private def log10 (n : ℕ) : ℕ :=
  if 2200 ≤ n then 93
  else if 1600 ≤ n then 89
  else if 1000 ≤ n then 85
  else if 400 ≤ n then 76
  else if 220 ≤ n then 70
  else if 110 ≤ n then 63
  else if 30 ≤ n then 50
  else 35

private lemma exp_div10_lt {k : ℕ} {x : ℝ} (hx : 0 < x)
    (h : ((2718281829 : ℝ) / 1000000000) ^ k ≤ x ^ 10) :
    ((k : ℝ) / 10) ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le hx]
  have hpow : (Real.exp ((k : ℝ) / 10)) ^ 10 ≤ x ^ 10 := by
    rw [← Real.exp_nat_mul]
    have heq : (10 : ℕ) * ((k : ℝ) / 10) = (k : ℕ) * (1 : ℝ) := by ring
    rw [heq, Real.exp_nat_mul]
    have he1 : Real.exp 1 ≤ (2718281829 : ℝ) / 1000000000 := by
      have := Real.exp_one_lt_d9; linarith
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 k).trans h
  exact le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) hx.le hpow

private lemma log10_le_log {n : ℕ} (h7 : 7 ≤ n) :
    ((log10 n : ℝ) / 10) ≤ Real.log (5 * (n : ℝ)) := by
  have hx : (0 : ℝ) < 5 * (n : ℝ) := by positivity
  unfold log10
  split_ifs with h1 h2 h3 h4 h5 h6 h7'
  · apply exp_div10_lt hx
    have : (11000 : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (show 11000 ≤ 5 * n by omega)
    exact (by norm_num : ((2718281829 : ℝ) / 1000000000) ^ 93 ≤ (11000 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by positivity) this 10)
  · apply exp_div10_lt hx
    have : (8000 : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (show 8000 ≤ 5 * n by omega)
    exact (by norm_num : ((2718281829 : ℝ) / 1000000000) ^ 89 ≤ (8000 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by positivity) this 10)
  · apply exp_div10_lt hx
    have : (5000 : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (show 5000 ≤ 5 * n by omega)
    exact (by norm_num : ((2718281829 : ℝ) / 1000000000) ^ 85 ≤ (5000 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by positivity) this 10)
  · apply exp_div10_lt hx
    have : (2000 : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (show 2000 ≤ 5 * n by omega)
    exact (by norm_num : ((2718281829 : ℝ) / 1000000000) ^ 76 ≤ (2000 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by positivity) this 10)
  · apply exp_div10_lt hx
    have : (1100 : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (show 1100 ≤ 5 * n by omega)
    exact (by norm_num : ((2718281829 : ℝ) / 1000000000) ^ 70 ≤ (1100 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by positivity) this 10)
  · apply exp_div10_lt hx
    have : (550 : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (show 550 ≤ 5 * n by omega)
    exact (by norm_num : ((2718281829 : ℝ) / 1000000000) ^ 63 ≤ (550 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by positivity) this 10)
  · apply exp_div10_lt hx
    have : (150 : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (show 150 ≤ 5 * n by omega)
    exact (by norm_num : ((2718281829 : ℝ) / 1000000000) ^ 50 ≤ (150 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by positivity) this 10)
  · apply exp_div10_lt hx
    have : (35 : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (show 35 ≤ 5 * n by omega)
    exact (by norm_num : ((2718281829 : ℝ) / 1000000000) ^ 35 ≤ (35 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by positivity) this 10)

private def checkOne (n p : ℕ) : Bool :=
  let d := p * (2 - n % 2) - 1
  let L := log10 n
  decide (p ≤ 3599) && decide (n + d ≤ 3599) &&
  decide (100 * p * p < 2 * n * L * L) &&
  isPrime3600 p && isPrime3600 (n - d) && isPrime3600 (n + d)

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n0, p :: rest => checkOne n0 p && checkChunk (n0 + 1) rest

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
    (i : ℕ) (hi : i < L.length) {n : ℕ} (h7 : 7 ≤ n) (hn : n0 + i = n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * OMA.S_oeis_a261628.np n - 1)).Prime ∧
      (n + (p * OMA.S_oeis_a261628.np n - 1)).Prime := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨hple, hsumle⟩, hbd⟩, hpp⟩, hpm⟩, hpp2⟩ := h1
  let p := L[i]
  refine ⟨p, isPrime3600_sound hple hpp, ?_,
    isPrime3600_sound (by omega) hpm, isPrime3600_sound hsumle hpp2⟩
  have hlog : ((log10 n : ℝ) / 10) ≤ Real.log (5 * (n : ℝ)) := log10_le_log h7
  have hsq : (p : ℝ) ^ 2 < (Real.sqrt (2 * (n : ℝ)) * ((log10 n : ℝ) / 10)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
    have hbdR : (100 : ℝ) * (p : ℝ) * (p : ℝ) < 2 * (n : ℝ) * (log10 n : ℝ) * (log10 n : ℝ) := by
      exact_mod_cast hbd
    nlinarith
  have hlt1 : (p : ℝ) < Real.sqrt (2 * (n : ℝ)) * ((log10 n : ℝ) / 10) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  exact lt_of_lt_of_le hlt1 (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _))

private def ch0 : List ℕ := [5, 2, 3, 2, 7, 3, 7, 2, 3, 2, 7, 3, 13, 2, 3, 5, 7, 3, 7, 2, 5, 5, 13, 7, 13, 5, 5, 2, 7, 3, 7, 5, 3, 2, 13, 3, 31, 2, 3, 17, 7, 3, 13, 2, 11, 5, 7, 7, 13, 2, 5, 11, 13, 7, 19, 5, 5, 2, 7, 3, 7, 11, 3, 2, 13, 13, 7, 17, 5, 2, 7, 3, 19, 5, 3, 11, 31, 3, 13, 2, 17, 5, 19, 19, 13, 5, 5, 17, 7, 7, 31, 5, 3, 2, 13, 3, 7, 2, 3, 2, 7, 3, 31, 2, 3, 23, 61, 7, 13, 17, 11, 5, 13, 19, 19, 5, 17, 29, 13, 7, 31, 11, 3, 11, 19, 3, 7, 2]
private lemma ok0 : checkChunk 7 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [5, 29, 31, 13, 13, 5, 11, 41, 7, 3, 7, 17, 11, 5, 19, 7, 13, 11, 5, 2, 19, 13, 7, 5, 23, 2, 13, 3, 37, 17, 3, 29, 31, 3, 13, 2, 23, 5, 7, 13, 19, 2, 5, 11, 13, 7, 19, 5, 11, 23, 7, 3, 7, 5, 11, 5, 43, 43, 31, 2, 3, 2, 31, 13, 43, 17, 11, 5, 31, 13, 7, 17, 17, 53, 19, 7, 13, 11, 17, 29, 19, 13, 7, 11, 23, 5, 31, 43, 61, 17, 3, 2, 31, 3, 79, 2, 3, 5, 7, 3, 7, 2, 5, 23, 13, 37, 31, 5, 71, 17, 7, 3, 37, 5, 23, 11, 13, 13, 31, 2, 17, 29, 7, 13, 19, 2, 11, 11]
private lemma ok1 : checkChunk 135 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [7, 7, 43, 2, 5, 23, 13, 7, 43, 5, 5, 2, 7, 3, 7, 41, 3, 2, 13, 13, 127, 17, 23, 23, 7, 3, 19, 11, 23, 11, 61, 7, 13, 29, 17, 71, 19, 19, 31, 5, 11, 17, 13, 13, 31, 23, 3, 2, 43, 3, 37, 2, 3, 17, 37, 31, 13, 41, 11, 5, 31, 7, 13, 17, 11, 11, 19, 19, 19, 11, 17, 2, 19, 37, 31, 11, 29, 5, 61, 3, 7, 53, 29, 17, 37, 43, 19, 2, 3, 11, 7, 3, 19, 2, 11, 5, 43, 7, 13, 41, 5, 17, 19, 7, 31, 11, 11, 2, 13, 13, 7, 29, 23, 2, 67, 3, 31, 11, 3, 53, 37, 3, 13, 2, 71, 5, 31, 37]
private lemma ok2 : checkChunk 263 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [19, 5, 5, 23, 7, 7, 61, 23, 3, 11, 19, 43, 7, 23, 5, 17, 61, 13, 13, 5, 11, 23, 31, 3, 7, 17, 17, 11, 31, 19, 13, 11, 41, 59, 7, 3, 7, 41, 11, 5, 13, 151, 67, 17, 5, 2, 7, 3, 19, 5, 3, 11, 61, 3, 13, 2, 17, 5, 19, 79, 13, 5, 5, 17, 7, 73, 151, 5, 3, 2, 19, 3, 151, 2, 3, 17, 37, 103, 31, 5, 29, 53, 7, 7, 13, 17, 11, 11, 13, 31, 19, 11, 5, 59, 7, 19, 157, 11, 3, 17, 13, 181, 7, 47, 5, 59, 7, 73, 43, 5, 3, 23, 61, 3, 19, 2, 17, 101, 61, 31, 13, 5, 11, 29, 7, 13, 31, 83]
private lemma ok3 : checkChunk 391 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [29, 11, 43, 61, 151, 17, 17, 47, 37, 43, 43, 107, 11, 5, 31, 7, 13, 17, 71, 41, 19, 19, 79, 11, 101, 2, 43, 13, 61, 23, 29, 47, 43, 3, 67, 17, 47, 29, 37, 151, 13, 2, 41, 83, 7, 73, 43, 2, 5, 23, 79, 31, 31, 41, 5, 2, 13, 43, 31, 5, 23, 17, 13, 3, 37, 47, 17, 23, 31, 13, 13, 2, 23, 11, 7, 13, 19, 2, 5, 11, 43, 7, 31, 23, 5, 2, 13, 7, 7, 5, 11, 2, 43, 3, 7, 23, 3, 2, 31, 13, 13, 11, 23, 5, 31, 19, 7, 17, 107, 41, 13, 7, 13, 23, 41, 29, 19, 3, 7, 11, 23, 11, 43, 43, 31, 2, 3, 23]
private lemma ok4 : checkChunk 519 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [7, 3, 43, 2, 11, 5, 7, 19, 37, 2, 5, 41, 19, 7, 31, 11, 11, 23, 13, 13, 7, 5, 23, 29, 13, 43, 61, 83, 3, 17, 211, 3, 61, 2, 29, 5, 37, 13, 43, 17, 5, 23, 13, 19, 19, 5, 17, 17, 79, 3, 37, 11, 41, 5, 19, 13, 31, 29, 5, 17, 67, 13, 19, 5, 29, 11, 31, 3, 43, 29, 17, 5, 43, 19, 13, 11, 5, 17, 73, 13, 97, 23, 11, 2, 13, 73, 7, 47, 17, 2, 37, 3, 13, 11, 3, 5, 67, 13, 7, 47, 5, 5, 73, 37, 19, 5, 71, 2, 73, 3, 31, 41, 3, 5, 61, 31, 7, 23, 5, 29, 7, 43, 19, 47, 3, 41, 157, 7]
private lemma ok5 : checkChunk 647 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [37, 17, 101, 5, 19, 109, 31, 41, 41, 23, 13, 13, 37, 71, 71, 11, 19, 3, 37, 17, 113, 29, 151, 13, 13, 29, 29, 131, 7, 103, 19, 17, 47, 11, 13, 7, 43, 83, 17, 23, 7, 3, 7, 5, 11, 5, 61, 31, 37, 2, 3, 2, 31, 163, 79, 5, 23, 11, 7, 3, 103, 47, 17, 41, 19, 7, 13, 11, 17, 17, 19, 19, 37, 5, 11, 59, 13, 13, 31, 17, 3, 2, 31, 3, 109, 2, 3, 53, 67, 73, 13, 23, 11, 5, 13, 7, 13, 5, 11, 23, 13, 67, 277, 53, 3, 2, 61, 3, 127, 2, 3, 17, 61, 73, 31, 41, 29, 53, 37, 7, 13, 17, 11, 11, 13, 19, 19, 23]
private lemma ok6 : checkChunk 775 ch6 = true := by decide
private lemma len6 : ch6.length = 128 := by decide
private def ch7 : List ℕ := [17, 47, 43, 43, 31, 11, 3, 29, 31, 13, 7, 17, 5, 47, 31, 61, 151, 5, 101, 23, 61, 3, 43, 23, 41, 5, 19, 61, 79, 11, 5, 29, 7, 37, 31, 5, 3, 29, 13, 3, 67, 2, 89, 47, 7, 31, 43, 2, 41, 23, 67, 7, 37, 47, 11, 41, 13, 37, 79, 5, 101, 23, 13, 13, 31, 41, 3, 47, 43, 3, 37, 2, 23, 29, 7, 151, 13, 2, 11, 53, 31, 7, 67, 17, 5, 11, 43, 31, 73, 11, 17, 2, 19, 7, 241, 11, 23, 5, 19, 31, 7, 29, 29, 137, 97, 13, 13, 41, 3, 11, 37, 3, 7, 2, 5, 11, 43, 37, 13, 5, 11, 53, 7, 3, 7, 41, 11, 5]
private lemma ok7 : checkChunk 903 ch7 = true := by decide
private lemma len7 : ch7.length = 128 := by decide
private def ch8 : List ℕ := [19, 31, 37, 29, 5, 2, 61, 13, 31, 5, 11, 5, 61, 3, 7, 53, 17, 41, 103, 19, 13, 71, 41, 17, 7, 3, 7, 23, 11, 5, 31, 181, 31, 17, 5, 2, 37, 43, 19, 11, 23, 11, 211, 7, 13, 53, 17, 5, 19, 67, 13, 11, 71, 17, 67, 19, 37, 53, 3, 2, 61, 3, 31, 2, 3, 17, 7, 3, 31, 2, 53, 113, 7, 7, 13, 2, 11, 11, 79, 7, 19, 41, 5, 59, 67, 7, 97, 53, 11, 2, 31, 151, 7, 47, 29, 2, 37, 13, 43, 11, 23, 41, 31, 19, 19, 23, 167, 71, 43, 79, 13, 23, 257, 29, 37, 43, 151, 23, 53, 11, 43, 31, 61, 53, 47, 47, 7, 3]
private lemma ok8 : checkChunk 1031 ch8 = true := by decide
private lemma len8 : ch8.length = 128 := by decide
private def ch9 : List ℕ := [43, 29, 11, 5, 61, 37, 37, 29, 5, 23, 19, 31, 43, 5, 227, 29, 13, 3, 61, 41, 71, 29, 79, 61, 31, 2, 137, 47, 7, 13, 61, 2, 11, 11, 31, 43, 43, 17, 5, 41, 19, 7, 31, 11, 11, 17, 13, 13, 7, 11, 23, 41, 19, 13, 277, 53, 3, 83, 67, 3, 19, 2, 29, 5, 7, 37, 13, 2, 5, 131, 79, 109, 19, 23, 5, 2, 43, 7, 67, 11, 11, 5, 19, 31, 7, 29, 53, 17, 31, 151, 79, 17, 29, 101, 31, 3, 43, 17, 41, 11, 31, 19, 31, 23, 41, 17, 37, 19, 31, 5, 11, 11, 13, 163, 151, 23, 17, 23, 97, 151, 43, 2, 3, 23, 7, 3, 7, 2]
private lemma ok9 : checkChunk 1159 ch9 = true := by decide
private lemma len9 : ch9.length = 128 := by decide
private def ch10 : List ℕ := [5, 5, 13, 7, 13, 5, 5, 2, 7, 3, 7, 5, 3, 2, 19, 3, 151, 2, 3, 47, 127, 61, 13, 5, 11, 5, 7, 7, 13, 29, 11, 41, 43, 31, 109, 23, 5, 2, 37, 67, 97, 23, 53, 47, 31, 181, 97, 17, 47, 23, 31, 31, 43, 11, 41, 53, 67, 19, 109, 83, 197, 131, 61, 37, 31, 101, 47, 53, 73, 37, 67, 41, 41, 149, 73, 31, 37, 2, 59, 59, 7, 31, 79, 2, 11, 41, 67, 37, 73, 29, 5, 41, 61, 37, 79, 53, 17, 53, 67, 7, 61, 11, 71, 5, 19, 103, 67, 17, 29, 47, 31, 13, 73, 17, 29, 11, 31, 3, 79, 17, 41, 41, 43, 19, 13, 113, 41, 17]
private lemma ok10 : checkChunk 1287 ch10 = true := by decide
private lemma len10 : ch10.length = 128 := by decide
private def ch11 : List ℕ := [97, 67, 37, 5, 11, 167, 13, 31, 127, 29, 3, 2, 61, 3, 31, 2, 3, 131, 7, 3, 13, 2, 11, 5, 13, 7, 13, 5, 5, 23, 7, 7, 151, 83, 3, 2, 43, 73, 7, 23, 5, 2, 31, 13, 13, 11, 11, 5, 31, 13, 7, 17, 17, 11, 19, 31, 13, 11, 107, 47, 37, 3, 7, 23, 53, 5, 31, 151, 61, 2, 3, 2, 7, 3, 43, 2, 3, 83, 7, 3, 37, 2, 47, 23, 13, 97, 31, 5, 197, 23, 7, 13, 37, 101, 23, 11, 13, 43, 31, 53, 17, 17, 7, 13, 31, 17, 11, 71, 31, 13, 43, 17, 5, 41, 31, 19, 79, 11, 11, 23, 37, 7, 7, 23, 29, 5, 19, 163]
private lemma ok11 : checkChunk 1415 ch11 = true := by decide
private lemma len11 : ch11.length = 128 := by decide
private def ch12 : List ℕ := [241, 29, 23, 2, 37, 3, 19, 29, 3, 53, 31, 3, 13, 2, 71, 5, 61, 19, 19, 5, 5, 17, 7, 7, 97, 23, 3, 281, 13, 43, 7, 47, 5, 17, 7, 43, 31, 11, 3, 101, 31, 7, 37, 17, 107, 5, 19, 19, 103, 5, 71, 53, 13, 7, 31, 113, 3, 11, 19, 3, 7, 2, 5, 29, 7, 43, 13, 2, 3, 23, 7, 3, 7, 2, 5, 5, 19, 19, 43, 401, 5, 2, 13, 37, 31, 5, 29, 17, 79, 3, 37, 17, 23, 29, 31, 13, 19, 29, 23, 11, 271, 13, 19, 83, 11, 11, 139, 7, 43, 23, 17, 23, 43, 19, 37, 83, 41, 2, 61, 3, 7, 23, 3, 2, 31, 43, 73, 59]
private lemma ok12 : checkChunk 1543 ch12 = true := by decide
private lemma len12 : ch12.length = 128 := by decide
private def ch13 : List ℕ := [53, 53, 37, 37, 19, 29, 71, 11, 43, 7, 13, 191, 17, 29, 103, 37, 61, 11, 53, 17, 181, 43, 31, 47, 3, 2, 127, 31, 43, 17, 83, 23, 7, 3, 37, 53, 41, 23, 13, 7, 13, 101, 47, 23, 7, 73, 61, 53, 23, 11, 13, 13, 31, 83, 17, 17, 7, 3, 31, 47, 11, 5, 181, 7, 13, 83, 5, 23, 73, 61, 19, 23, 11, 2, 79, 7, 7, 71, 29, 2, 139, 151, 7, 17, 23, 2, 151, 13, 19, 71, 29, 11, 127, 127, 13, 23, 101, 5, 103, 31, 13, 53, 107, 53, 139, 79, 157, 23, 83, 2, 199, 3, 7, 59, 3, 2, 277, 103, 13, 29, 71, 5, 97, 37, 7, 89, 191, 101]
private lemma ok13 : checkChunk 1671 ch13 = true := by decide
private lemma len13 : ch13.length = 128 := by decide
private def ch14 : List ℕ := [13, 67, 61, 53, 71, 29, 19, 3, 61, 71, 23, 11, 79, 103, 61, 47, 179, 29, 7, 163, 43, 131, 11, 23, 127, 19, 37, 53, 5, 23, 19, 61, 31, 23, 47, 17, 13, 13, 37, 71, 29, 47, 31, 73, 151, 17, 23, 53, 61, 13, 19, 107, 29, 11, 421, 67, 79, 17, 11, 431, 13, 7, 73, 71, 17, 2, 43, 3, 7, 11, 3, 2, 61, 3, 7, 2, 3, 2, 31, 163, 139, 5, 71, 53, 7, 3, 103, 89, 101, 53, 13, 97, 61, 11, 107, 47, 7, 163, 37, 5, 53, 17, 13, 151, 31, 2, 29, 23, 7, 43, 43, 2, 23, 41, 37, 19, 37, 149, 17, 83, 13, 7, 163, 5, 11, 47, 79, 13]
private lemma ok14 : checkChunk 1799 ch14 = true := by decide
private lemma len14 : ch14.length = 128 := by decide
private def ch15 : List ℕ := [61, 11, 23, 29, 19, 31, 61, 23, 59, 29, 37, 31, 61, 5, 11, 5, 31, 37, 67, 17, 41, 41, 79, 19, 79, 11, 41, 89, 43, 67, 97, 23, 29, 47, 13, 163, 31, 17, 53, 17, 37, 31, 19, 29, 23, 11, 67, 13, 43, 2, 107, 53, 103, 37, 31, 41, 5, 17, 13, 7, 127, 5, 11, 2, 13, 3, 7, 23, 3, 2, 67, 3, 13, 2, 3, 5, 97, 13, 7, 17, 5, 5, 31, 61, 19, 71, 17, 2, 13, 7, 67, 11, 71, 5, 19, 3, 7, 23, 29, 113, 127, 13, 151, 17, 53, 11, 7, 3, 19, 17, 107, 23, 43, 7, 13, 23, 41, 23, 19, 67, 37, 11, 173, 17, 13, 193, 37, 29]
private lemma ok15 : checkChunk 1927 ch15 = true := by decide
private lemma len15 : ch15.length = 128 := by decide
private def ch16 : List ℕ := [29, 29, 31, 3, 31, 11, 23, 563, 37, 13, 67, 2, 71, 101, 31, 37, 19, 5, 11, 29, 7, 7, 61, 5, 11, 41, 19, 103, 31, 2, 3, 2, 157, 13, 73, 5, 23, 173, 7, 3, 43, 17, 17, 23, 13, 7, 13, 53, 41, 59, 7, 13, 97, 11, 23, 11, 31, 13, 31, 113, 17, 53, 37, 61, 103, 5, 11, 5, 151, 7, 13, 107, 17, 71, 181, 79, 139, 11, 5, 2, 7, 3, 7, 131, 3, 2, 13, 31, 61, 83, 17, 17, 7, 3, 13, 101, 11, 5, 157, 13, 67, 29, 5, 11, 79, 31, 19, 41, 431, 89, 79, 7, 37, 53, 71, 5, 43, 151, 31, 17, 47, 23, 37, 13, 43, 47, 41, 11]
private lemma ok16 : checkChunk 2055 ch16 = true := by decide
private lemma len16 : ch16.length = 128 := by decide
private def ch17 : List ℕ := [31, 43, 97, 29, 101, 53, 79, 31, 13, 41, 191, 29, 43, 43, 181, 23, 71, 11, 73, 151, 67, 47, 3, 23, 67, 3, 31, 2, 59, 5, 61, 37, 37, 59, 5, 83, 79, 61, 19, 113, 17, 23, 13, 7, 67, 83, 23, 5, 79, 73, 151, 53, 107, 17, 31, 613, 103, 2, 3, 53, 31, 19, 7, 47, 5, 23, 109, 19, 31, 23, 17, 17, 13, 7, 37, 281, 23, 5, 151, 13, 127, 89, 23, 23, 31, 13, 19, 2, 3, 11, 37, 19, 7, 17, 5, 5, 73, 7, 13, 71, 11, 2, 13, 109, 7, 11, 23, 2, 19, 3, 181, 29, 3, 23, 61, 43, 13, 17, 89, 5, 7, 19, 37, 17, 41, 83, 43, 19]
private lemma ok17 : checkChunk 2183 ch17 = true := by decide
private lemma len17 : ch17.length = 128 := by decide
private def ch18 : List ℕ := [31, 23, 71, 17, 19, 37, 31, 11, 23, 59, 13, 13, 181, 29, 17, 23, 31, 31, 19, 11, 59, 23, 61, 19, 43, 2, 5, 23, 43, 67, 31, 5, 5, 2, 7, 3, 37, 5, 3, 149, 43, 3, 151, 2, 17, 59, 61, 13, 13, 11, 11, 11, 31, 7, 19, 17, 11, 11, 13, 7, 103, 11, 17, 2, 19, 3, 7, 11, 3, 2, 31, 43, 7, 17, 5, 2, 7, 3, 79, 5, 3, 23, 151, 3, 109, 2, 41, 53, 19, 79, 151, 5, 71, 17, 7, 67, 31, 5, 29, 71, 13, 31, 127, 2, 23, 53, 7, 43, 139, 2, 83, 23, 127, 7, 43, 17, 11, 23, 13, 19, 43, 5, 41, 107, 13, 19, 67, 11]
private lemma ok18 : checkChunk 2311 ch18 = true := by decide
private lemma len18 : ch18.length = 128 := by decide
private def ch19 : List ℕ := [3, 179, 19, 3, 61, 2, 23, 29, 31, 13, 73, 5, 53, 53, 7, 7, 19, 173, 11, 41, 19, 7, 79, 41, 5, 47, 67, 37, 127, 5, 53, 2, 61, 3, 331, 29, 3, 137, 67, 31, 43, 71, 23, 101, 61, 19, 19, 23, 71, 53, 43, 7, 103, 71, 47, 29, 37, 127, 61, 41, 23, 59, 43, 73, 37, 23, 47, 17, 127, 43, 43, 17, 173, 5, 37, 19, 43, 47, 41, 71, 61, 37, 19, 71, 167, 137, 67, 3, 151, 41, 89, 5, 181, 43, 61, 29, 5, 149, 7, 61, 19, 5, 3, 53, 67, 3, 7, 2, 5, 5, 73, 67, 163, 53, 5, 2, 79, 67, 37, 71, 101, 29, 19, 43, 97, 83, 107, 47]
private lemma ok19 : checkChunk 2439 ch19 = true := by decide
private lemma len19 : ch19.length = 128 := by decide
private def ch20 : List ℕ := [127, 13, 103, 11, 23, 11, 127, 67, 19, 17, 101, 53, 31, 19, 79, 53, 107, 17, 7, 73, 31, 23, 59, 59, 43, 163, 127, 59, 53, 47, 67, 61, 61, 5, 59, 23, 61, 7, 13, 29, 191, 53, 79, 31, 61, 11, 5, 29, 7, 37, 61, 101, 3, 167, 13, 73, 67, 17, 47, 17, 7, 43, 79, 41, 41, 41, 157, 7, 43, 29, 47, 11, 19, 97, 331, 11, 311, 53, 13, 7, 31, 53, 29, 17, 43, 3, 7, 17, 23, 173, 37, 13, 13, 2, 3, 23, 31, 43, 7, 17, 5, 5, 61, 7, 13, 41, 11, 2, 13, 7, 7, 11, 71, 2, 19, 3, 7, 47, 3, 2, 67, 3, 19, 2, 3, 11, 7, 3]
private lemma ok20 : checkChunk 2567 ch20 = true := by decide
private lemma len20 : ch20.length = 128 := by decide
private def ch21 : List ℕ := [13, 2, 11, 5, 13, 7, 13, 5, 5, 23, 7, 7, 61, 11, 3, 2, 19, 61, 7, 53, 5, 2, 61, 43, 13, 5, 11, 5, 31, 3, 7, 47, 41, 11, 73, 19, 19, 11, 71, 29, 7, 3, 31, 41, 11, 5, 13, 163, 61, 17, 5, 29, 7, 43, 19, 47, 3, 23, 67, 7, 37, 23, 47, 5, 19, 37, 31, 71, 71, 17, 13, 13, 37, 281, 29, 11, 19, 3, 61, 23, 23, 29, 67, 13, 13, 41, 53, 53, 7, 37, 19, 17, 11, 293, 13, 7, 43, 53, 5, 2, 7, 3, 7, 11, 3, 2, 61, 181, 367, 47, 29, 107, 31, 73, 43, 5, 23, 11, 127, 19, 19, 113, 17, 101, 19, 67, 31, 11]
private lemma ok21 : checkChunk 2695 ch21 = true := by decide
private lemma len21 : ch21.length = 128 := by decide
private def ch22 : List ℕ := [131, 17, 37, 13, 31, 5, 29, 71, 13, 61, 277, 23, 3, 59, 61, 3, 163, 2, 113, 5, 67, 79, 13, 29, 5, 101, 13, 61, 103, 5, 101, 2, 103, 3, 61, 11, 3, 29, 19, 13, 157, 23, 23, 197, 31, 223, 19, 5, 83, 41, 31, 7, 43, 17, 41, 101, 19, 19, 199, 11, 5, 17, 43, 43, 31, 5, 29, 89, 13, 3, 61, 17, 59, 53, 61, 61, 103, 2, 101, 281, 7, 103, 157, 2, 11, 71, 31, 79, 61, 113, 5, 29, 13, 19, 151, 5, 83, 17, 19, 3, 127, 23, 29, 47, 31, 13, 43, 17, 23, 191, 7, 19, 19, 17, 101, 41, 31, 7, 109, 41, 107, 29, 19, 109, 241, 5, 23, 59]
private lemma ok22 : checkChunk 2823 ch22 = true := by decide
private lemma len22 : ch22.length = 128 := by decide
private def ch23 : List ℕ := [13, 181, 67, 23, 3, 53, 181, 3, 43, 2, 59, 5, 7, 19, 199, 2, 5, 41, 31, 97, 139, 281, 47, 149, 37, 37, 61, 11, 23, 137, 19, 43, 67, 29, 17, 17, 151, 31, 73, 11, 29, 113, 31, 13, 43, 47, 41, 41, 43, 19]
private lemma ok23 : checkChunk 2951 ch23 = true := by decide
private lemma len23 : ch23.length = 50 := by decide

lemma solve_all {n : ℕ} (h6 : 6 < n) (h3000 : n ≤ 3000) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (n - (p * OMA.S_oeis_a261628.np n - 1)).Prime ∧
      (n + (p * OMA.S_oeis_a261628.np n - 1)).Prime := by
  have hq : (n - 7) / 128 < 24 := by omega
  generalize hk : (n - 7) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 7 ch0 ok0 (n - 7) (by rw [len0]; omega) (by omega) (by omega)
  · exact solve_chunk 135 ch1 ok1 (n - 135) (by rw [len1]; omega) (by omega) (by omega)
  · exact solve_chunk 263 ch2 ok2 (n - 263) (by rw [len2]; omega) (by omega) (by omega)
  · exact solve_chunk 391 ch3 ok3 (n - 391) (by rw [len3]; omega) (by omega) (by omega)
  · exact solve_chunk 519 ch4 ok4 (n - 519) (by rw [len4]; omega) (by omega) (by omega)
  · exact solve_chunk 647 ch5 ok5 (n - 647) (by rw [len5]; omega) (by omega) (by omega)
  · exact solve_chunk 775 ch6 ok6 (n - 775) (by rw [len6]; omega) (by omega) (by omega)
  · exact solve_chunk 903 ch7 ok7 (n - 903) (by rw [len7]; omega) (by omega) (by omega)
  · exact solve_chunk 1031 ch8 ok8 (n - 1031) (by rw [len8]; omega) (by omega) (by omega)
  · exact solve_chunk 1159 ch9 ok9 (n - 1159) (by rw [len9]; omega) (by omega) (by omega)
  · exact solve_chunk 1287 ch10 ok10 (n - 1287) (by rw [len10]; omega) (by omega) (by omega)
  · exact solve_chunk 1415 ch11 ok11 (n - 1415) (by rw [len11]; omega) (by omega) (by omega)
  · exact solve_chunk 1543 ch12 ok12 (n - 1543) (by rw [len12]; omega) (by omega) (by omega)
  · exact solve_chunk 1671 ch13 ok13 (n - 1671) (by rw [len13]; omega) (by omega) (by omega)
  · exact solve_chunk 1799 ch14 ok14 (n - 1799) (by rw [len14]; omega) (by omega) (by omega)
  · exact solve_chunk 1927 ch15 ok15 (n - 1927) (by rw [len15]; omega) (by omega) (by omega)
  · exact solve_chunk 2055 ch16 ok16 (n - 2055) (by rw [len16]; omega) (by omega) (by omega)
  · exact solve_chunk 2183 ch17 ok17 (n - 2183) (by rw [len17]; omega) (by omega) (by omega)
  · exact solve_chunk 2311 ch18 ok18 (n - 2311) (by rw [len18]; omega) (by omega) (by omega)
  · exact solve_chunk 2439 ch19 ok19 (n - 2439) (by rw [len19]; omega) (by omega) (by omega)
  · exact solve_chunk 2567 ch20 ok20 (n - 2567) (by rw [len20]; omega) (by omega) (by omega)
  · exact solve_chunk 2695 ch21 ok21 (n - 2695) (by rw [len21]; omega) (by omega) (by omega)
  · exact solve_chunk 2823 ch22 ok22 (n - 2823) (by rw [len22]; omega) (by omega) (by omega)
  · exact solve_chunk 2951 ch23 ok23 (n - 2951) (by rw [len23]; omega) (by omega) (by omega)

end OeisA261628R1H1

theorem OMA.solution : OMA.R_oeis_a261628_R1.H1 := fun _ h6 h3000 =>
  OeisA261628R1H1.solve_all h6 h3000
