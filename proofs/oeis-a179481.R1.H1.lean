import OMAReductions.R_oeis_a179481_R1

namespace OeisA179481R1H1

set_option maxRecDepth 8000

private def sp31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrime1000 (n : ℕ) : Bool :=
  2 ≤ n && sp31.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime1000_sound {n : ℕ} (hn : n ≤ 1000) (h : isPrime1000 n = true) : n.Prime := by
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

private def strip2 : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % 2 == 0 then strip2 fuel (x / 2) else x

private lemma strip2_eq : ∀ fuel x, x < 2 ^ fuel →
    strip2 fuel x = OMA.S_oeis_a179481.oddPart x
  | 0, x, hlt => by
      have hx0 : x = 0 := by simp at hlt; omega
      subst hx0; simp [strip2, OMA.S_oeis_a179481.oddPart]
  | fuel + 1, x, hlt => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      by_cases hx0 : x = 0
      · subst hx0
        simp only [strip2, Nat.zero_mod, beq_self_eq_true, ↓reduceIte, Nat.zero_div]
        have ih := strip2_eq fuel 0 (by positivity)
        simpa [OMA.S_oeis_a179481.oddPart] using ih
      simp only [strip2]
      unfold OMA.S_oeis_a179481.oddPart
      rw [Nat.factorization_def x Nat.prime_two]
      split_ifs with hmod
      · have hdvd : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        have hpos : 0 < x / 2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hdvd) (by omega)
        have hlt' : x / 2 < 2 ^ fuel := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          simpa [pow_succ] using hlt
        rw [strip2_eq fuel (x / 2) hlt']
        unfold OMA.S_oeis_a179481.oddPart
        rw [Nat.factorization_def (x / 2) Nat.prime_two]
        have hval : padicValNat 2 x = padicValNat 2 (x / 2) + 1 := by
          have hmul : x = 2 * (x / 2) := (Nat.mul_div_cancel' hdvd).symm
          conv_lhs => rw [hmul]
          rw [padicValNat.mul (by omega) hpos.ne', padicValNat.self (by omega), add_comm]
        rw [hval, pow_succ', ← Nat.div_div_eq_div_mul]
      · have hnd : ¬ 2 ∣ x := fun hdvd => hmod (by simp [Nat.mod_eq_zero_of_dvd hdvd])
        have hv0 : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd hnd
        rw [hv0, pow_zero, Nat.div_one]

private def fFast (n x : ℕ) : ℕ := strip2 10 (2 * n - 1 - x)

private lemma fFast_eq {n x : ℕ} (hn : n ≤ 500) :
    fFast n x = OMA.S_oeis_a179481.f n x := by
  unfold fFast OMA.S_oeis_a179481.f
  exact strip2_eq 10 (2 * n - 1 - x) (by omega)

private def perAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, k, x =>
      let y := fFast n x
      if y == 1 then k + 1 else perAux n fuel (k + 1) y

private def perFast (n : ℕ) : ℕ := perAux n 300 0 1

private lemma perAux_spec {n : ℕ} (hn : n ≤ 500) :
    ∀ fuel k x, x = (OMA.S_oeis_a179481.f n)^[k] 1 →
      (∀ j, 0 < j → j ≤ k → (OMA.S_oeis_a179481.f n)^[j] 1 ≠ 1) →
      perAux n fuel k x ≠ 0 →
      OMA.S_oeis_a179481.per n = perAux n fuel k x
  | 0, _, _, _, _, hne => absurd rfl hne
  | fuel + 1, k, x, hx, hlt, hne => by
      simp only [perAux] at hne ⊢
      have hy : fFast n x = (OMA.S_oeis_a179481.f n)^[k + 1] 1 := by
        rw [fFast_eq hn, hx, Function.iterate_succ_apply']
      split_ifs at hne ⊢ with heq
      · have h1 : (OMA.S_oeis_a179481.f n)^[k + 1] 1 = 1 := by
          rw [← hy]; simpa using heq
        unfold OMA.S_oeis_a179481.per
        apply le_antisymm
        · exact Nat.sInf_le ⟨by omega, h1⟩
        · refine le_csInf ⟨k + 1, by omega, h1⟩ ?_
          rintro p ⟨hp0, hp1⟩
          by_contra hltp
          exact hlt p hp0 (by omega) hp1
      · have hne1 : (OMA.S_oeis_a179481.f n)^[k + 1] 1 ≠ 1 := by
          rw [← hy]; simpa using heq
        have hlt' : ∀ j, 0 < j → j ≤ k + 1 → (OMA.S_oeis_a179481.f n)^[j] 1 ≠ 1 := by
          intro j hj0 hjle
          by_cases hjk : j ≤ k
          · exact hlt j hj0 hjk
          · have hjeq : j = k + 1 := by omega
            subst hjeq; exact hne1
        exact perAux_spec hn fuel (k + 1) (fFast n x) hy hlt' hne

private lemma perFast_eq {n : ℕ} (hn : n ≤ 500) (hne : perFast n ≠ 0) :
    OMA.S_oeis_a179481.per n = perFast n :=
  perAux_spec hn 300 0 1 rfl (fun j h1 h2 => by omega) hne

private def scanPer : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × Bool
  | 0, _, mxIdx, mxPer => (mxIdx, mxPer, true)
  | steps + 1, k, mxIdx, mxPer =>
      let pk := perFast k
      let ok := (pk != 0) && (pk ≤ mxPer || isPrime1000 (2 * k - 1))
      let (mxIdx', mxPer') := if mxPer < pk then (k, pk) else (mxIdx, mxPer)
      let res := scanPer steps (k + 1) mxIdx' mxPer'
      (res.1, res.2.1, ok && res.2.2)

private lemma scanPer_spec :
    ∀ steps k mxIdx mxPer,
      2 ≤ k → k + steps ≤ 501 →
      (mxPer = 0 ∨ (2 ≤ mxIdx ∧ mxIdx < k ∧ OMA.S_oeis_a179481.per mxIdx = mxPer)) →
      (scanPer steps k mxIdx mxPer).2.2 = true →
      let r := scanPer steps k mxIdx mxPer
      (r.2.1 = 0 ∨ (2 ≤ r.1 ∧ r.1 < k + steps ∧ OMA.S_oeis_a179481.per r.1 = r.2.1)) ∧
      ∀ n, k ≤ n → n < k + steps →
        (∀ j, 2 ≤ j → j < n → OMA.S_oeis_a179481.per j < OMA.S_oeis_a179481.per n) →
        (2 * n - 1).Prime
  | 0, k, mxIdx, mxPer, _, _, hmx, _ =>
      ⟨by simpa [scanPer] using hmx, fun n h1 h2 _ => by omega⟩
  | steps + 1, k, mxIdx, mxPer, hk2, hle501, hmx, hok => by
      simp only [scanPer, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hok
      obtain ⟨⟨hpkne, hpkok⟩, hrest⟩ := hok
      have hpk : OMA.S_oeis_a179481.per k = perFast k := perFast_eq (by omega) hpkne
      set p := if mxPer < perFast k then (k, perFast k) else (mxIdx, mxPer)
      have hmx' : p.2 = 0 ∨ (2 ≤ p.1 ∧ p.1 < k + 1 ∧ OMA.S_oeis_a179481.per p.1 = p.2) := by
        dsimp only [p]
        split_ifs with hlt
        · exact Or.inr ⟨hk2, by omega, hpk⟩
        · rcases hmx with h0 | ⟨hm1, hm2, hm3⟩
          · exact Or.inl h0
          · exact Or.inr ⟨hm1, by omega, hm3⟩
      have ih := scanPer_spec steps (k + 1) p.1 p.2 (by omega) (by omega) hmx' hrest
      refine ⟨?_, ?_⟩
      · have heq : k + 1 + steps = k + (steps + 1) := by omega
        simpa [scanPer, p, heq] using ih.1
      · intro n hn1 hn2 hrec
        by_cases hnk : n = k
        · subst hnk
          rcases hpkok with hle | hpr
          · rcases hmx with h0 | ⟨hm1, hm2, hm3⟩
            · omega
            · have hlt := hrec mxIdx hm1 hm2
              rw [hm3, hpk] at hlt
              omega
          · exact isPrime1000_sound (by omega) hpr
        · exact ih.2 n (by omega) (by omega) hrec

set_option maxHeartbeats 1000000 in
private lemma blk0 : scanPer 100 2 0 0 = (100, 50, true) := by decide
set_option maxHeartbeats 1000000 in
private lemma blk1 : scanPer 100 102 100 50 = (195, 97, true) := by decide
set_option maxHeartbeats 1000000 in
private lemma blk2 : scanPer 100 202 195 97 = (300, 150, true) := by decide
set_option maxHeartbeats 1000000 in
private lemma blk3 : scanPer 100 302 300 150 = (399, 199, true) := by decide
set_option maxHeartbeats 1000000 in
private lemma blk4 : scanPer 99 402 399 199 = (496, 248, true) := by decide

theorem h1 : OMA.R_oeis_a179481_R1.H1 := by
  have hm2 : (0 : ℕ) = 0 ∨ (2 ≤ 0 ∧ 0 < 2 ∧ OMA.S_oeis_a179481.per 0 = 0) := Or.inl rfl

  have h0 := scanPer_spec 100 2 0 0 (by omega) (by omega) hm2 (by rw [blk0])
  have hm102 : (50 : ℕ) = 0 ∨ (2 ≤ 100 ∧ 100 < 102 ∧ OMA.S_oeis_a179481.per 100 = 50) := by
    have := h0.1; rw [blk0] at this; simpa using this
  have h1 := scanPer_spec 100 102 100 50 (by omega) (by omega) hm102 (by rw [blk1])
  have hm202 : (97 : ℕ) = 0 ∨ (2 ≤ 195 ∧ 195 < 202 ∧ OMA.S_oeis_a179481.per 195 = 97) := by
    have := h1.1; rw [blk1] at this; simpa using this
  have h2 := scanPer_spec 100 202 195 97 (by omega) (by omega) hm202 (by rw [blk2])
  have hm302 : (150 : ℕ) = 0 ∨ (2 ≤ 300 ∧ 300 < 302 ∧ OMA.S_oeis_a179481.per 300 = 150) := by
    have := h2.1; rw [blk2] at this; simpa using this
  have h3 := scanPer_spec 100 302 300 150 (by omega) (by omega) hm302 (by rw [blk3])
  have hm402 : (199 : ℕ) = 0 ∨ (2 ≤ 399 ∧ 399 < 402 ∧ OMA.S_oeis_a179481.per 399 = 199) := by
    have := h3.1; rw [blk3] at this; simpa using this
  have h4 := scanPer_spec 99 402 399 199 (by omega) (by omega) hm402 (by rw [blk4])
  intro n hge2 h500 hrec
  by_cases hc0 : n < 102
  · exact h0.2 n hge2 hc0 hrec
  by_cases hc1 : n < 202
  · exact h1.2 n (by omega) hc1 hrec
  by_cases hc2 : n < 302
  · exact h2.2 n (by omega) hc2 hrec
  by_cases hc3 : n < 402
  · exact h3.2 n (by omega) hc3 hrec
  exact h4.2 n (by omega) (by omega) hrec

end OeisA179481R1H1

theorem OMA.solution : OMA.R_oeis_a179481_R1.H1 := OeisA179481R1H1.h1
