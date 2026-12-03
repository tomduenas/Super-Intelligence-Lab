import OMAReductions.R_oeis_a167495_R1

namespace OeisA167495R1H1

set_option maxRecDepth 4000

private def aNext (k curA : ℕ) : ℕ :=
  if (k + 1) % 2 == 1 then curA + Nat.gcd (k + 1) curA
  else curA + Nat.gcd (k - 1) curA

private lemma aNext_eq {k : ℕ} (hk : 1 ≤ k) :
    aNext k (OMA.S_oeis_a167495.a k) = OMA.S_oeis_a167495.a (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold aNext
  change (if (m + 2) % 2 == 1 then OMA.S_oeis_a167495.a (m + 1) + Nat.gcd (m + 2) (OMA.S_oeis_a167495.a (m + 1))
    else OMA.S_oeis_a167495.a (m + 1) + Nat.gcd m (OMA.S_oeis_a167495.a (m + 1))) = OMA.S_oeis_a167495.a (m + 2)
  conv_rhs => unfold OMA.S_oeis_a167495.a
  by_cases hodd : (m + 2) % 2 = 1
  · simp [hodd]
  · simp

private def isRecVal (v : ℕ) : Bool :=
  v ≤ 3 || v == 5 || v == 13 || v == 31 || v == 61 || v == 139 || v == 283 || v == 571 || v == 1153

private def scanA : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × Bool
  | 0, _, curA, mxIdx, mxVal => (curA, mxIdx, mxVal, true)
  | steps + 1, k, curA, mxIdx, mxVal =>
      let nxtA := aNext k curA
      let dk := nxtA - curA
      let ok := dk ≤ mxVal || isRecVal dk
      let (mxIdx', mxVal') := if mxVal < dk then (k, dk) else (mxIdx, mxVal)
      let res := scanA steps (k + 1) nxtA mxIdx' mxVal'
      (res.1, res.2.1, res.2.2.1, ok && res.2.2.2)

private lemma scanA_spec :
    ∀ steps k curA mxIdx mxVal,
      1 ≤ k →
      curA = OMA.S_oeis_a167495.a k →
      (mxVal = 0 ∨ (1 ≤ mxIdx ∧ mxIdx < k ∧ OMA.S_oeis_a167495.d mxIdx = mxVal)) →
      (scanA steps k curA mxIdx mxVal).2.2.2 = true →
      let r := scanA steps k curA mxIdx mxVal
      r.1 = OMA.S_oeis_a167495.a (k + steps) ∧
      (r.2.2.1 = 0 ∨ (1 ≤ r.2.1 ∧ r.2.1 < k + steps ∧ OMA.S_oeis_a167495.d r.2.1 = r.2.2.1)) ∧
      ∀ n, k ≤ n → n < k + steps →
        (∀ m, 1 ≤ m → m < n → OMA.S_oeis_a167495.d m < OMA.S_oeis_a167495.d n) →
        isRecVal (OMA.S_oeis_a167495.d n) = true
  | 0, k, curA, mxIdx, mxVal, _, hcur, hmx, _ => by
      exact ⟨by simpa [scanA] using hcur, by simpa [scanA] using hmx, fun n h1 h2 _ => by omega⟩
  | steps + 1, k, curA, mxIdx, mxVal, hk1, hcur, hmx, hok => by
      simp only [scanA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
      have hnxt : aNext k curA = OMA.S_oeis_a167495.a (k + 1) := by
        rw [hcur]; exact aNext_eq hk1
      have hdk : aNext k curA - curA = OMA.S_oeis_a167495.d k := by
        rw [hnxt, hcur]; rfl
      set p := if mxVal < aNext k curA - curA then (k, aNext k curA - curA) else (mxIdx, mxVal)
      have hmx' : p.2 = 0 ∨ (1 ≤ p.1 ∧ p.1 < k + 1 ∧ OMA.S_oeis_a167495.d p.1 = p.2) := by
        dsimp only [p]
        split_ifs with hlt
        · exact Or.inr ⟨hk1, by omega, hdk.symm⟩
        · rcases hmx with h0 | ⟨hm1, hm2, hm3⟩
          · exact Or.inl h0
          · exact Or.inr ⟨hm1, by omega, hm3⟩
      have ih := scanA_spec steps (k + 1) (aNext k curA) p.1 p.2 (by omega) hnxt hmx' hok.2
      refine ⟨?_, ?_, ?_⟩
      · have heq : k + 1 + steps = k + (steps + 1) := by omega
        simpa [scanA, p, heq] using ih.1
      · have heq : k + 1 + steps = k + (steps + 1) := by omega
        simpa [scanA, p, heq] using ih.2.1
      · intro n hn1 hn2 hrec
        by_cases hnk : n = k
        · subst hnk
          rcases hok.1 with hle | hrv
          · rcases hmx with h0 | ⟨hm1, hm2, hm3⟩
            · rw [h0] at hle
              rw [hdk] at hle
              have hd0 : OMA.S_oeis_a167495.d n = 0 := by omega
              rw [hd0]; decide
            · have hlt := hrec mxIdx hm1 hm2
              rw [hm3, ← hdk] at hlt
              omega
          · rwa [hdk] at hrv
        · exact ih.2.2 n (by omega) (by omega) hrec

private lemma blk0 : scanA 500 1 2 0 0 = (783, 279, 139, true) := by decide
private lemma blk1 : scanA 500 501 783 279 139 = (1571, 567, 283, true) := by decide
private lemma blk2 : scanA 500 1001 1571 567 283 = (2653, 1143, 571, true) := by decide
private lemma blk3 : scanA 500 1501 2653 1143 571 = (3153, 1143, 571, true) := by decide
private lemma blk4 : scanA 500 2001 3153 1143 571 = (4811, 2307, 1153, true) := by decide
private lemma blk5 : scanA 500 2501 4811 2307 1153 = (5311, 2307, 1153, true) := by decide

theorem h1 : OMA.R_oeis_a167495_R1.H1 := by
  have ha1 : (2 : ℕ) = OMA.S_oeis_a167495.a 1 := rfl
  have hm1 : (0 : ℕ) = 0 ∨ (1 ≤ 0 ∧ 0 < 1 ∧ OMA.S_oeis_a167495.d 0 = 0) := Or.inl rfl

  have h0 := scanA_spec 500 1 2 0 0 (by omega) ha1 hm1 (by rw [blk0])
  have ha501 : (783 : ℕ) = OMA.S_oeis_a167495.a 501 := by
    have := h0.1; rw [blk0] at this; simpa using this
  have hm501 : (139 : ℕ) = 0 ∨ (1 ≤ 279 ∧ 279 < 501 ∧ OMA.S_oeis_a167495.d 279 = 139) := by
    have := h0.2.1; rw [blk0] at this; simpa using this
  have h1 := scanA_spec 500 501 783 279 139 (by omega) ha501 hm501 (by rw [blk1])
  have ha1001 : (1571 : ℕ) = OMA.S_oeis_a167495.a 1001 := by
    have := h1.1; rw [blk1] at this; simpa using this
  have hm1001 : (283 : ℕ) = 0 ∨ (1 ≤ 567 ∧ 567 < 1001 ∧ OMA.S_oeis_a167495.d 567 = 283) := by
    have := h1.2.1; rw [blk1] at this; simpa using this
  have h2 := scanA_spec 500 1001 1571 567 283 (by omega) ha1001 hm1001 (by rw [blk2])
  have ha1501 : (2653 : ℕ) = OMA.S_oeis_a167495.a 1501 := by
    have := h2.1; rw [blk2] at this; simpa using this
  have hm1501 : (571 : ℕ) = 0 ∨ (1 ≤ 1143 ∧ 1143 < 1501 ∧ OMA.S_oeis_a167495.d 1143 = 571) := by
    have := h2.2.1; rw [blk2] at this; simpa using this
  have h3 := scanA_spec 500 1501 2653 1143 571 (by omega) ha1501 hm1501 (by rw [blk3])
  have ha2001 : (3153 : ℕ) = OMA.S_oeis_a167495.a 2001 := by
    have := h3.1; rw [blk3] at this; simpa using this
  have hm2001 : (571 : ℕ) = 0 ∨ (1 ≤ 1143 ∧ 1143 < 2001 ∧ OMA.S_oeis_a167495.d 1143 = 571) := by
    have := h3.2.1; rw [blk3] at this; simpa using this
  have h4 := scanA_spec 500 2001 3153 1143 571 (by omega) ha2001 hm2001 (by rw [blk4])
  have ha2501 : (4811 : ℕ) = OMA.S_oeis_a167495.a 2501 := by
    have := h4.1; rw [blk4] at this; simpa using this
  have hm2501 : (1153 : ℕ) = 0 ∨ (1 ≤ 2307 ∧ 2307 < 2501 ∧ OMA.S_oeis_a167495.d 2307 = 1153) := by
    have := h4.2.1; rw [blk4] at this; simpa using this
  have h5 := scanA_spec 500 2501 4811 2307 1153 (by omega) ha2501 hm2501 (by rw [blk5])
  intro n h1' h3000 hrec hgt3
  have hrv : isRecVal (OMA.S_oeis_a167495.d n) = true := by
    by_cases hc0 : n < 501
    · exact h0.2.2 n h1' hc0 hrec
    by_cases hc1 : n < 1001
    · exact h1.2.2 n (by omega) hc1 hrec
    by_cases hc2 : n < 1501
    · exact h2.2.2 n (by omega) hc2 hrec
    by_cases hc3 : n < 2001
    · exact h3.2.2 n (by omega) hc3 hrec
    by_cases hc4 : n < 2501
    · exact h4.2.2 n (by omega) hc4 hrec
    exact h5.2.2 n (by omega) (by omega) hrec
  generalize hv : OMA.S_oeis_a167495.d n = v at hgt3 hrv
  simp only [isRecVal, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hrv
  rcases hrv with ((((((((hle | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · omega
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

end OeisA167495R1H1

theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := OeisA167495R1H1.h1
