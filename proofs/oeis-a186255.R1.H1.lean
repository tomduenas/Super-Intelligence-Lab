import OMAReductions.R_oeis_a186255_R1

namespace OeisA186255R1H1

set_option maxRecDepth 16000

private def uStep (n prev : ℕ) : ℕ :=
  let g := Nat.gcd prev (3 * n - 1)
  if prev ≥ g then prev - g else g - prev

private lemma uStep_eq (n : ℕ) :
    uStep (n + 2) (OMA.S_oeis_a186255.u (n + 1)) = OMA.S_oeis_a186255.u (n + 2) := by
  simp only [uStep, OMA.S_oeis_a186255.u]
  split_ifs <;> omega

private def isZeroOk (n : ℕ) : Bool :=
  n == 2 || n == 5 || n == 23 || n == 89 || n == 337 || n == 1335

private def scanU : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, cur => (cur, true)
  | steps + 1, n, cur =>
      let nxt := uStep (n + 1) cur
      let ok := nxt != 0 || isZeroOk (n + 1)
      let res := scanU steps (n + 1) nxt
      (res.1, ok && res.2)

private lemma scanU_spec :
    ∀ steps n cur,
      1 ≤ n →
      cur = OMA.S_oeis_a186255.u n →
      (scanU steps n cur).2 = true →
      (scanU steps n cur).1 = OMA.S_oeis_a186255.u (n + steps) ∧
      ∀ k, n < k → k ≤ n + steps → OMA.S_oeis_a186255.u k = 0 → isZeroOk k = true
  | 0, n, cur, _, hcur, _ => ⟨by simpa [scanU] using hcur, fun k hk1 hk2 _ => by omega⟩
  | steps + 1, n, cur, hn1, hcur, hok => by
      simp only [scanU, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hok
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hnxt : uStep (m + 1 + 1) cur = OMA.S_oeis_a186255.u (m + 1 + 1) := by
        rw [hcur]; exact uStep_eq m
      have ih := scanU_spec steps (m + 1 + 1) (uStep (m + 1 + 1) cur) (by omega) hnxt hok.2
      refine ⟨?_, ?_⟩
      · have heq : m + 1 + 1 + steps = m + 1 + (steps + 1) := by omega
        simpa [scanU, heq] using ih.1
      · intro k hk1 hk2 huk0
        by_cases hkeq : k = m + 1 + 1
        · subst hkeq
          rcases hok.1 with hne | hzo
          · rw [hnxt] at hne; exact absurd huk0 hne
          · exact hzo
        · exact ih.2 k (by omega) (by omega) huk0

private lemma blk0 : scanU 500 1 1 = (834, true) := by decide
private lemma blk1 : scanU 500 501 834 = (334, true) := by decide
private lemma blk2 : scanU 500 1001 334 = (3806, true) := by decide
private lemma blk3 : scanU 500 1501 3806 = (3306, true) := by decide
private lemma blk4 : scanU 500 2001 3306 = (2806, true) := by decide
private lemma blk5 : scanU 499 2501 2806 = (2307, true) := by decide

theorem h1 : OMA.R_oeis_a186255_R1.H1 := by
  have hu1 : (1 : ℕ) = OMA.S_oeis_a186255.u 1 := rfl

  have h0 := scanU_spec 500 1 1 (by omega) hu1 (by rw [blk0])
  have hu501 : (834 : ℕ) = OMA.S_oeis_a186255.u 501 := by
    have := h0.1; rw [blk0] at this; simpa using this
  have h1 := scanU_spec 500 501 834 (by omega) hu501 (by rw [blk1])
  have hu1001 : (334 : ℕ) = OMA.S_oeis_a186255.u 1001 := by
    have := h1.1; rw [blk1] at this; simpa using this
  have h2 := scanU_spec 500 1001 334 (by omega) hu1001 (by rw [blk2])
  have hu1501 : (3806 : ℕ) = OMA.S_oeis_a186255.u 1501 := by
    have := h2.1; rw [blk2] at this; simpa using this
  have h3 := scanU_spec 500 1501 3806 (by omega) hu1501 (by rw [blk3])
  have hu2001 : (3306 : ℕ) = OMA.S_oeis_a186255.u 2001 := by
    have := h3.1; rw [blk3] at this; simpa using this
  have h4 := scanU_spec 500 2001 3306 (by omega) hu2001 (by rw [blk4])
  have hu2501 : (2806 : ℕ) = OMA.S_oeis_a186255.u 2501 := by
    have := h4.1; rw [blk4] at this; simpa using this
  have h5 := scanU_spec 499 2501 2806 (by omega) hu2501 (by rw [blk5])
  intro n hgt2 h3000 hu0
  have hzo : isZeroOk n = true := by
    by_cases hc0 : n ≤ 501
    · exact h0.2 n (by omega) hc0 hu0
    by_cases hc1 : n ≤ 1001
    · exact h1.2 n (by omega) hc1 hu0
    by_cases hc2 : n ≤ 1501
    · exact h2.2 n (by omega) hc2 hu0
    by_cases hc3 : n ≤ 2001
    · exact h3.2 n (by omega) hc3 hu0
    by_cases hc4 : n ≤ 2501
    · exact h4.2 n (by omega) hc4 hu0
    exact h5.2 n (by omega) (by omega) hu0
  simp only [isZeroOk, Bool.or_eq_true, beq_iff_eq] at hzo
  rcases hzo with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · omega
  · decide
  · decide
  · decide
  · decide
  · decide

end OeisA186255R1H1

theorem OMA.solution : OMA.R_oeis_a186255_R1.H1 := OeisA186255R1H1.h1
