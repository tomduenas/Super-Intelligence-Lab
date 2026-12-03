import OMAReductions.R_oeis_a332018_R1

namespace OeisA332018R1H1

set_option maxRecDepth 8000

private def stripDiv (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % p == 0 then stripDiv p fuel (x / p) else x

private lemma stripDiv_eq {p : ℕ} (hp : p.Prime) :
    ∀ fuel x, 0 < x → x < p ^ fuel →
      stripDiv p fuel x = x / p ^ padicValNat p x
  | 0, x, hx, hlt => by
      simp at hlt; omega
  | fuel + 1, x, hx, hlt => by
      have : Fact p.Prime := ⟨hp⟩
      simp only [stripDiv]
      split_ifs with hmod
      · have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        have hpos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx hdvd) hp.pos
        have hlt' : x / p < p ^ fuel := by
          rw [Nat.div_lt_iff_lt_mul hp.pos]
          simpa [pow_succ] using hlt
        rw [stripDiv_eq hp fuel (x / p) hpos hlt']
        have hval : padicValNat p x = padicValNat p (x / p) + 1 := by
          have hmul : x = p * (x / p) := (Nat.mul_div_cancel' hdvd).symm
          conv_lhs => rw [hmul]
          rw [padicValNat.mul hp.ne_zero hpos.ne', padicValNat.self hp.one_lt, add_comm]
        rw [hval, pow_succ', ← Nat.div_div_eq_div_mul]
      · have hnd : ¬ p ∣ x := fun hdvd => hmod (by simp [Nat.mod_eq_zero_of_dvd hdvd])
        have hv0 : padicValNat p x = 0 := padicValNat.eq_zero_of_not_dvd hnd
        rw [hv0, pow_zero, Nat.div_one]

private def rem23Fast (x : ℕ) : ℕ :=
  stripDiv 3 16 (stripDiv 2 25 x)

private lemma rem23Fast_eq {x : ℕ} (hx : 0 < x) (hlt : x < 2 ^ 25) :
    rem23Fast x = OMA.S_oeis_a332018.removeTwoThree x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold rem23Fast OMA.S_oeis_a332018.removeTwoThree
  rw [stripDiv_eq Nat.prime_two 25 x hx hlt]
  have hdvd2 : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd
  have hpos2 : 0 < x / 2 ^ padicValNat 2 x :=
    Nat.div_pos (Nat.le_of_dvd hx hdvd2) (by positivity)
  have hle2 : x / 2 ^ padicValNat 2 x ≤ x := Nat.div_le_self _ _
  have hlt3 : x / 2 ^ padicValNat 2 x < 3 ^ 16 := by omega
  rw [stripDiv_eq Nat.prime_three 16 _ hpos2 hlt3]
  have hv3 : padicValNat 3 (x / 2 ^ padicValNat 2 x) = padicValNat 3 x := by
    have hmul : 2 ^ padicValNat 2 x * (x / 2 ^ padicValNat 2 x) = x := Nat.mul_div_cancel' hdvd2
    have h1 : padicValNat 3 x = padicValNat 3 (2 ^ padicValNat 2 x) + padicValNat 3 (x / 2 ^ padicValNat 2 x) := by
      conv_lhs => rw [← hmul]
      rw [padicValNat.mul (by positivity) hpos2.ne']
    have h2 : padicValNat 3 (2 ^ padicValNat 2 x) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hdvd
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
      omega
    omega
  rw [hv3, Nat.div_div_eq_div_mul]

private def aFast (x : ℕ) : ℕ :=
  if x % 2 == 0 || x % 3 == 0 then rem23Fast x else rem23Fast (5 * x + 1)

private lemma aFast_eq {x : ℕ} (hx : 0 < x) (hlt : 5 * x + 1 < 2 ^ 25) :
    aFast x = OMA.S_oeis_a332018.a x := by
  unfold aFast OMA.S_oeis_a332018.a
  by_cases h23 : x % 2 = 0 ∨ x % 3 = 0
  · have hb : (x % 2 == 0 || x % 3 == 0) = true := by
      rcases h23 with h | h <;> simp [h]
    rw [if_pos hb, if_pos h23]
    exact rem23Fast_eq hx (by omega)
  · have hb : (x % 2 == 0 || x % 3 == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => h23 (Or.inl h), fun h => h23 (Or.inr h)⟩
    rw [if_neg (by simp [hb]), if_neg h23]
    exact rem23Fast_eq (by omega) hlt

private def dropsBelow : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, x =>
      if decide (5 * x + 1 < 2 ^ 25) then
        let y := aFast x
        if decide (0 < y && y < n) then true
        else dropsBelow fuel n y
      else false

private lemma dropsBelow_sound :
    ∀ fuel n x, 0 < x → dropsBelow fuel n x = true →
      ∃ t : ℕ, 0 < t ∧ 0 < OMA.S_oeis_a332018.a^[t] x ∧ OMA.S_oeis_a332018.a^[t] x < n
  | 0, _, _, _, h => by simp [dropsBelow] at h
  | fuel + 1, n, x, hx, h => by
      simp only [dropsBelow] at h
      split_ifs at h with hlt hok
      · have hlt' : 5 * x + 1 < 2 ^ 25 := of_decide_eq_true hlt
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hok
        have hy : aFast x = OMA.S_oeis_a332018.a x := aFast_eq hx hlt'
        exact ⟨1, by omega, by simpa [hy] using hok.1, by simpa [hy] using hok.2⟩
      · have hlt' : 5 * x + 1 < 2 ^ 25 := of_decide_eq_true hlt
        have hy : aFast x = OMA.S_oeis_a332018.a x := aFast_eq hx hlt'
        have hypos : 0 < aFast x := by
          rw [hy]
          unfold OMA.S_oeis_a332018.a OMA.S_oeis_a332018.removeTwoThree
          have hpos_r : ∀ z > 0, 0 < z / (2 ^ padicValNat 2 z * 3 ^ padicValNat 3 z) := by
            intro z hz
            have hc : Nat.Coprime (2 ^ padicValNat 2 z) (3 ^ padicValNat 3 z) :=
              ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
            have hdvd := hc.mul_dvd_of_dvd_of_dvd (pow_padicValNat_dvd (p := 2) (n := z))
              (pow_padicValNat_dvd (p := 3) (n := z))
            exact Nat.div_pos (Nat.le_of_dvd hz hdvd) (by positivity)
          split_ifs
          · exact hpos_r x hx
          · exact hpos_r (5 * x + 1) (by omega)
        obtain ⟨t, ht, hpos, hlt_n⟩ := dropsBelow_sound fuel n (aFast x) hypos h
        refine ⟨t + 1, by omega, ?_, ?_⟩
        · rwa [Function.iterate_succ_apply, ← hy]
        · rwa [Function.iterate_succ_apply, ← hy]

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, count + 1 =>
      (if lo % 2 == 0 || lo % 3 == 0 then true else dropsBelow 25 lo lo) &&
      checkRange (lo + 1) count

private lemma checkRange_sound :
    ∀ count lo n, lo ≤ n → n < lo + count →
      checkRange lo count = true →
      ¬ (n % 2 = 0 ∨ n % 3 = 0) →
      dropsBelow 25 n n = true
  | 0, lo, n, hle, hlt, _, _ => by omega
  | count + 1, lo, n, hle, hlt, hok, hnd => by
      simp only [checkRange, Bool.and_eq_true] at hok
      by_cases heq : n = lo
      · subst heq
        have hb : (n % 2 == 0 || n % 3 == 0) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun h => hnd (Or.inl h), fun h => hnd (Or.inr h)⟩
        have h1 := hok.1
        rw [if_neg (by simp [hb])] at h1
        exact h1
      · exact checkRange_sound count (lo + 1) n (by omega) (by omega) hok.2 hnd

set_option maxHeartbeats 1000000 in
private lemma ok0 : checkRange 2 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok1 : checkRange 502 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok2 : checkRange 1002 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok3 : checkRange 1502 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok4 : checkRange 2002 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok5 : checkRange 2502 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok6 : checkRange 3002 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok7 : checkRange 3502 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok8 : checkRange 4002 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok9 : checkRange 4502 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok10 : checkRange 5002 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok11 : checkRange 5502 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok12 : checkRange 6002 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok13 : checkRange 6502 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok14 : checkRange 7002 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok15 : checkRange 7502 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok16 : checkRange 8002 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok17 : checkRange 8502 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok18 : checkRange 9002 500 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma ok19 : checkRange 9502 499 = true := by decide

private lemma a_one : OMA.S_oeis_a332018.a 1 = 1 := by
  have h := aFast_eq (x := 1) (by omega) (by omega)
  rw [← h]; decide

private lemma a_div23_lt {n : ℕ} (h2 : 2 ≤ n) (h23 : n % 2 = 0 ∨ n % 3 = 0) :
    0 < OMA.S_oeis_a332018.a n ∧ OMA.S_oeis_a332018.a n < n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold OMA.S_oeis_a332018.a OMA.S_oeis_a332018.removeTwoThree
  rw [if_pos h23]
  have hc : Nat.Coprime (2 ^ padicValNat 2 n) (3 ^ padicValNat 3 n) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hdvd := hc.mul_dvd_of_dvd_of_dvd (pow_padicValNat_dvd (p := 2) (n := n))
    (pow_padicValNat_dvd (p := 3) (n := n))
  have hge2 : 2 ≤ 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n := by
    rcases h23 with h | h
    · have hv : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h)
      have h1 : 2 ≤ 2 ^ padicValNat 2 n := le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hv)
      have h3 : 1 ≤ 3 ^ padicValNat 3 n := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · have hv : 1 ≤ padicValNat 3 n := one_le_padicValNat_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h)
      have h1 : 3 ≤ 3 ^ padicValNat 3 n := le_trans (by omega : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by omega) hv)
      have h2' : 1 ≤ 2 ^ padicValNat 2 n := Nat.one_le_pow _ _ (by omega)
      nlinarith
  exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity), Nat.div_lt_self (by omega) hge2⟩

theorem h1 : OMA.R_oeis_a332018_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn0 hn10000
      by_cases hn1 : n = 1
      · subst hn1
        exact ⟨0, 1, by omega, by simpa using a_one⟩
      have h2 : 2 ≤ n := by omega
      have hdrop : ∃ t : ℕ, 0 < t ∧ 0 < OMA.S_oeis_a332018.a^[t] n ∧ OMA.S_oeis_a332018.a^[t] n < n := by
        by_cases h23 : n % 2 = 0 ∨ n % 3 = 0
        · obtain ⟨hp, hl⟩ := a_div23_lt h2 h23
          exact ⟨1, by omega, by simpa using hp, by simpa using hl⟩
        · have hdb : dropsBelow 25 n n = true := by
            have hq : (n - 2) / 500 < 20 := by omega
            generalize hk : (n - 2) / 500 = k at hq
            interval_cases k

            · exact checkRange_sound 500 2 n (by omega) (by omega) ok0 h23
            · exact checkRange_sound 500 502 n (by omega) (by omega) ok1 h23
            · exact checkRange_sound 500 1002 n (by omega) (by omega) ok2 h23
            · exact checkRange_sound 500 1502 n (by omega) (by omega) ok3 h23
            · exact checkRange_sound 500 2002 n (by omega) (by omega) ok4 h23
            · exact checkRange_sound 500 2502 n (by omega) (by omega) ok5 h23
            · exact checkRange_sound 500 3002 n (by omega) (by omega) ok6 h23
            · exact checkRange_sound 500 3502 n (by omega) (by omega) ok7 h23
            · exact checkRange_sound 500 4002 n (by omega) (by omega) ok8 h23
            · exact checkRange_sound 500 4502 n (by omega) (by omega) ok9 h23
            · exact checkRange_sound 500 5002 n (by omega) (by omega) ok10 h23
            · exact checkRange_sound 500 5502 n (by omega) (by omega) ok11 h23
            · exact checkRange_sound 500 6002 n (by omega) (by omega) ok12 h23
            · exact checkRange_sound 500 6502 n (by omega) (by omega) ok13 h23
            · exact checkRange_sound 500 7002 n (by omega) (by omega) ok14 h23
            · exact checkRange_sound 500 7502 n (by omega) (by omega) ok15 h23
            · exact checkRange_sound 500 8002 n (by omega) (by omega) ok16 h23
            · exact checkRange_sound 500 8502 n (by omega) (by omega) ok17 h23
            · exact checkRange_sound 500 9002 n (by omega) (by omega) ok18 h23
            · exact checkRange_sound 499 9502 n (by omega) (by omega) ok19 h23
          exact dropsBelow_sound 25 n n hn0 hdb
      obtain ⟨t, _, hpos, hlt⟩ := hdrop
      obtain ⟨k, m, hm, hper⟩ := ih (OMA.S_oeis_a332018.a^[t] n) hlt hpos (by omega)
      refine ⟨k + t, m, hm, ?_⟩
      have h1' : OMA.S_oeis_a332018.a^[k + t + m] n = OMA.S_oeis_a332018.a^[k + m] (OMA.S_oeis_a332018.a^[t] n) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have h2' : OMA.S_oeis_a332018.a^[k + t] n = OMA.S_oeis_a332018.a^[k] (OMA.S_oeis_a332018.a^[t] n) := by
        rw [← Function.iterate_add_apply]
      rw [h1', h2', hper]

end OeisA332018R1H1

theorem OMA.solution : OMA.R_oeis_a332018_R1.H1 := OeisA332018R1H1.h1
