import OMAReductions.R_oeis_a287299_R1

namespace OeisA287299R1H1

set_option maxRecDepth 2000

private def sp31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrime1000 (n : ℕ) : Bool :=
  2 ≤ n && sp31.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime1000_iff {n : ℕ} (hn : n ≤ 1000) : isPrime1000 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime1000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hle : n.minFac ≤ 31 := by nlinarith
    have hmem : n.minFac ∈ sp31 := by
      have hall : ∀ q ∈ Finset.range 32, q.Prime → q ∈ sp31 := by decide
      exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
    rcases h.2 n.minFac hmem with hnot | hmod
    · exact hnot hsq
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isPrime1000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne]
    refine ⟨hp.two_le, fun p hpmem => ?_⟩
    by_cases hsq : p * p ≤ n
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hp2 : 2 ≤ p := by
        have hall : ∀ q ∈ sp31, 2 ≤ q := by decide
        exact hall p hpmem
      rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself
      · omega
      · subst hself; nlinarith
    · left; exact hsq

private def isNonprimeSF (v : ℕ) : Bool :=
  1 ≤ v && !isPrime1000 v && sp31.all (fun p => v % (p * p) != 0)

private lemma isNonprimeSF_sound {v : ℕ} (hv : v ≤ 1000) (h : isNonprimeSF v = true) :
    OMA.S_oeis_a287299.IsNonprimeSquarefree v := by
  simp only [isNonprimeSF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hv1, hnp⟩, hsf⟩ := h
  refine ⟨by omega, ?_, fun hprime => by
    have := (isPrime1000_iff hv).mpr hprime; simp [hnp] at this⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hsq : p * p ≤ v := Nat.le_of_dvd (by omega) hdvd
  have hle : p ≤ 31 := by nlinarith
  have hmem : p ∈ sp31 := by
    have hall : ∀ q ∈ Finset.range 32, q.Prime → q ∈ sp31 := by decide
    exact hall p (Finset.mem_range.mpr (by omega)) hp
  exact hsf p hmem (Nat.mod_eq_zero_of_dvd hdvd)

private lemma properPrimePow_of_pow {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    OMA.S_oeis_a287299.IsProperPrimePow (p ^ e) := by
  refine ⟨hp.isPrimePow.pow (by omega), fun hprime => ?_⟩
  rcases hprime.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega)) with h1 | hself
  · exact hp.ne_one h1
  · have hle : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith

private def checkOne (n w : ℕ) : Bool :=
  let p := w % 32
  let e := w / 32
  let u := p ^ e
  decide (2 ≤ e) && decide (p ≤ 1000) && isPrime1000 p &&
  decide (u ≤ n) && decide (n - u ≤ 1000) && isNonprimeSF (n - u)

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n0, w :: rest => checkOne n0 w && checkChunk (n0 + 1) rest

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
    0 < OMA.S_oeis_a287299.a n := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨he, hple⟩, hpp⟩, hule⟩, hvle⟩, hsf⟩ := h1
  let u := (L[i] % 32) ^ (L[i] / 32)
  unfold OMA.S_oeis_a287299.a
  refine Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    properPrimePow_of_pow ((isPrime1000_iff hple).mp hpp) he,
    isNonprimeSF_sound hvle hsf⟩⟩

private def ch0 : List ℕ := [66, 66, 67, 69, 98, 66, 66, 69, 162, 66, 66, 67, 130, 66, 66, 67, 162, 66, 66, 67, 99, 98, 98, 67, 66, 66, 130, 69, 66, 66, 67, 69, 98, 66, 67, 69, 66, 66, 66, 69, 66, 66, 98, 67, 98, 98, 67, 99, 130, 66, 66, 99, 130, 66, 66, 67, 66, 98, 98, 67, 66, 66, 130, 99, 98, 66, 67, 131, 130, 66, 67, 69, 66, 66, 67, 69, 98, 66, 66, 99, 66, 66, 66, 67, 98, 66, 98, 67, 99, 66, 66, 131, 130, 98, 98, 67, 66, 66, 66, 69, 66, 66, 98, 67, 66, 66, 67, 75, 66, 66, 66, 69, 66, 66, 66, 67, 66, 66, 98, 67, 98, 66, 67, 99, 130, 66, 66, 99]
private lemma ok0 : checkChunk 109 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [130, 98, 66, 67, 66, 66, 98, 67, 98, 98, 67, 99, 99, 66, 66, 71, 66, 98, 98, 67, 66, 66, 66, 69, 98, 66, 66, 67, 130, 66, 98, 67, 66, 66, 66, 69, 98, 98, 98, 67, 66, 66, 69, 69, 98, 66, 67, 69, 99, 66, 67, 77, 66, 66, 66, 69, 98, 66, 66, 67, 162, 98, 66, 67, 130, 66, 66, 67, 66, 66, 66, 67, 66, 98, 98, 67, 66, 66, 130, 69, 98, 66, 67, 69, 130, 66, 66, 69, 66, 66, 66, 67, 98, 66, 66, 67, 66, 66, 98, 67, 98, 66, 66, 71, 99, 98, 66, 67, 66, 130, 98, 67, 66, 66, 130, 69, 98, 98, 67, 99, 130, 66, 66, 69, 66, 66, 98, 67]
private lemma ok1 : checkChunk 237 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [98, 66, 67, 99, 66, 66, 67, 99, 98, 66, 66, 71, 162, 66, 98, 67, 66, 98, 67, 99, 66, 66, 130, 71, 66, 66, 67, 99, 98, 66, 66, 69, 66, 66, 66, 67, 98, 66, 66, 67, 194, 66, 66, 67, 130, 66, 66, 67, 99, 66, 66, 67, 66, 98, 66, 67, 66, 66, 98, 67, 98, 66, 67, 69, 130, 66, 66, 69, 66, 66, 98, 67, 98, 66, 66, 69, 66, 66, 98, 67, 98, 66, 67, 71, 66, 66, 66, 69, 98, 98, 66, 67, 66, 66, 66, 67, 98, 66, 98, 67, 99, 66, 67, 77, 66, 66, 67, 69, 66, 66, 66, 69, 66, 66, 98, 67, 98, 66, 67, 71, 66, 66, 66, 131, 66, 98, 98, 67]
private lemma ok2 : checkChunk 365 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [66, 67, 69, 69, 66, 66, 130, 99, 66, 66, 67, 71, 66, 66, 67, 69, 66, 66, 67, 99, 98, 66, 66, 99, 130, 66, 66, 67, 66, 66, 66, 67, 98, 98, 98, 67, 99, 66, 66, 99, 130, 66, 98, 67, 66, 66, 66, 69, 66, 66, 98, 67, 98, 66, 66, 75, 66, 66, 98, 67, 98, 98, 66, 75, 66, 66, 66, 67, 98, 98, 66, 67, 66, 66, 98, 67, 66, 66, 67, 99, 98, 66, 67, 69, 66, 66, 67, 69, 98, 98, 66, 69, 66, 66, 66, 67, 98, 66, 98, 67, 66, 66, 66, 131, 98, 98, 66, 67, 66, 66, 98, 67, 98, 66, 67, 69, 99, 66, 67, 81, 66, 66, 66, 69, 98, 66, 66, 67]
private lemma ok3 : checkChunk 493 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [162, 66, 98, 67, 130, 66, 66, 71, 99, 66, 66, 67, 66, 98, 98, 67, 66, 66, 66, 69, 98, 66, 98, 67, 130, 66, 67, 69, 66, 66, 67, 69, 66, 98, 66, 99, 98, 66, 66, 67, 130, 66, 98, 67, 130, 66, 66, 101, 66, 98, 66, 67, 66, 66, 66, 67, 98, 66, 98, 67, 130, 66, 66, 71, 66, 66, 98, 67, 66, 98, 66, 69, 66, 66, 98, 67, 98, 66, 66, 71, 66, 66, 66, 67, 98, 98, 66, 67, 66, 66, 66, 67, 98, 66, 98, 67, 66, 66, 66, 69, 66, 66, 98, 67, 66, 98, 66, 69, 98, 67, 98, 67, 130, 66, 66, 71, 130, 66, 98, 67, 66, 98, 67, 99, 66, 66, 130, 69]
private lemma ok4 : checkChunk 621 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [66, 66, 67, 71, 66, 98, 67, 69, 66, 66, 66, 131, 98, 66, 66, 67, 130, 66, 66, 67, 130, 66, 66, 67, 99, 66, 66, 67, 162, 98, 98, 67, 66, 66, 66, 69, 66, 66, 98, 67, 66, 66, 67, 69, 66, 66, 66, 69, 66, 66, 66, 67, 98, 66, 66, 67, 130, 66, 66, 67, 66, 66, 66, 67, 98, 98, 98, 67, 66, 66, 66, 69, 66, 66, 98, 67, 98, 66, 67, 69, 130, 66, 67, 69, 130, 66, 66, 131, 162, 66, 66, 67, 99, 66, 98, 67, 99, 66, 66, 71, 99, 98, 98, 67, 66, 130, 66, 69, 98, 66, 98, 67, 99, 66, 67, 71, 66, 66, 67, 69, 66, 66, 67, 131, 66, 66, 66, 69]
private lemma ok5 : checkChunk 749 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [98, 66, 98, 67, 130, 66, 66, 71, 130, 98, 98, 67, 66, 66, 69, 99, 66, 66, 67, 69, 66, 66, 66, 71, 66, 66, 66, 67, 66, 66, 66, 67, 66, 66, 98, 67, 98, 66, 67, 99, 66, 66, 66, 69, 66, 98, 98, 67, 66, 66, 66, 69, 98, 66, 98, 67, 130, 66, 67, 75, 66, 66, 66, 69, 98, 66, 66, 67, 162, 66, 66, 67, 130, 66, 98, 67, 66, 98, 66, 75, 98, 67, 66, 67, 66, 66, 66, 67, 98, 66, 98, 67, 66, 66, 67, 71, 66, 66, 67, 69, 66, 66, 67, 69, 98, 66, 66, 69, 130, 66, 98, 67, 66, 66, 66, 99, 66, 98, 98, 67, 66, 66, 66, 99]
private lemma ok6 : checkChunk 877 ch6 = true := by decide
private lemma len6 : ch6.length = 124 := by decide

lemma solve_all {n : ℕ} (h108 : 108 < n) (h1000 : n ≤ 1000) : 0 < OMA.S_oeis_a287299.a n := by
  have hq : (n - 109) / 128 < 7 := by omega
  generalize hk : (n - 109) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 109 ch0 ok0 (n - 109) (by rw [len0]; omega) (by omega)
  · exact solve_chunk 237 ch1 ok1 (n - 237) (by rw [len1]; omega) (by omega)
  · exact solve_chunk 365 ch2 ok2 (n - 365) (by rw [len2]; omega) (by omega)
  · exact solve_chunk 493 ch3 ok3 (n - 493) (by rw [len3]; omega) (by omega)
  · exact solve_chunk 621 ch4 ok4 (n - 621) (by rw [len4]; omega) (by omega)
  · exact solve_chunk 749 ch5 ok5 (n - 749) (by rw [len5]; omega) (by omega)
  · exact solve_chunk 877 ch6 ok6 (n - 877) (by rw [len6]; omega) (by omega)

end OeisA287299R1H1

theorem OMA.solution : OMA.R_oeis_a287299_R1.H1 := fun _ h108 h1000 =>
  OeisA287299R1H1.solve_all h108 h1000
