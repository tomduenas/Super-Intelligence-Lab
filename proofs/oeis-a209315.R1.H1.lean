import OMAReductions.R_oeis_a209315_R1

namespace OeisA209315R1H1

set_option maxRecDepth 8000

private def sp79 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private def isPrime6000 (n : ℕ) : Bool :=
  2 ≤ n && sp79.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime6000_sound {n : ℕ} (hn : n ≤ 6000) (h : isPrime6000 n = true) : n.Prime := by
  simp only [isPrime6000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ 79 := by nlinarith
  have hmem : n.minFac ∈ sp79 := by
    have hall : ∀ q ∈ Finset.range 80, q.Prime → q ∈ sp79 := by decide
    exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
  rcases h.2 n.minFac hmem with hnot | hmod
  · exact hnot hsq
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * geomSum p e

private lemma practical_one : OMA.S_oeis_a209315.Practical 1 := by
  refine ⟨by omega, fun k hk => ?_⟩
  have h1 : ∑ d ∈ (1 : ℕ).divisors, d = 1 := by decide
  rw [h1] at hk
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma divisors_mul_prime_pow_succ {a p e : ℕ} (ha0 : 0 < a) (hp : p.Prime) (hnd : ¬ p ∣ a) :
    (a * p ^ (e + 1)).divisors = a.divisors ∪ (a * p ^ e).divisors.image (· * p) ∧
    Disjoint a.divisors ((a * p ^ e).divisors.image (· * p)) := by
  have hdisj : Disjoint a.divisors ((a * p ^ e).divisors.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro d hda hdb
    rw [Nat.mem_divisors] at hda
    rw [Finset.mem_image] at hdb
    obtain ⟨d', _, rfl⟩ := hdb
    exact hnd (dvd_trans ⟨d', mul_comm d' p⟩ hda.1)
  refine ⟨?_, hdisj⟩
  ext d
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
  have hne1 : a * p ^ (e + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)
  have hne2 : a * p ^ e ≠ 0 := Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)
  constructor
  · rintro ⟨hdvd, _⟩
    by_cases hpd : p ∣ d
    · right
      obtain ⟨d', rfl⟩ := hpd
      refine ⟨d', ⟨?_, hne2⟩, mul_comm d' p⟩
      have hdvd' : p * d' ∣ p * (a * p ^ e) := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
    · left
      have hcop : Nat.Coprime d (p ^ (e + 1)) :=
        (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right (e + 1)
      exact ⟨hcop.dvd_of_dvd_mul_right hdvd, by omega⟩
  · rintro (⟨hda, _⟩ | ⟨d', ⟨hd', _⟩, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_left hda _, hne1⟩
    · refine ⟨?_, hne1⟩
      rw [pow_succ, ← mul_assoc]
      exact mul_dvd_mul_right hd' p

private lemma practical_mul_prime_pow {a p : ℕ}
    (ha : OMA.S_oeis_a209315.Practical a) (hp : p.Prime) (hnd : ¬ p ∣ a)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) :
    ∀ e : ℕ,
      OMA.S_oeis_a209315.Practical (a * p ^ e) ∧
      ∑ d ∈ (a * p ^ e).divisors, d = (∑ d ∈ a.divisors, d) * geomSum p e := by
  intro e
  induction e with
  | zero =>
      simpa [geomSum] using ha
  | succ e ih =>
      obtain ⟨hprac_b, hsig_b⟩ := ih
      set b := a * p ^ e
      have ⟨hdiv, hdisj⟩ := divisors_mul_prime_pow_succ (e := e) ha.1 hp hnd
      have hinj : Function.Injective (· * p) := fun x y h => Nat.eq_of_mul_eq_mul_right hp.pos h
      have hsum_eq :
          ∑ d ∈ (a * p ^ (e + 1)).divisors, d =
          (∑ d ∈ a.divisors, d) + p * (∑ d ∈ b.divisors, d) := by
        rw [hdiv, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj h),
          ← Finset.sum_mul, mul_comm]
      have hsig_eq :
          ∑ d ∈ (a * p ^ (e + 1)).divisors, d = (∑ d ∈ a.divisors, d) * geomSum p (e + 1) := by
        rw [hsum_eq, hsig_b, geomSum]
        ring
      refine ⟨⟨Nat.mul_pos ha.1 (pow_pos hp.pos _), fun k hk => ?_⟩, hsig_eq⟩
      rw [hsum_eq] at hk
      set S := ∑ d ∈ a.divisors, d
      set B := ∑ d ∈ b.divisors, d
      have hqr : ∃ q r, q ≤ B ∧ r ≤ S ∧ r + q * p = k := by
        by_cases hdivk : k / p ≤ B
        · refine ⟨k / p, k % p, hdivk, ?_, ?_⟩
          · have hmod := Nat.mod_lt k hp.pos
            omega
          · have hdm := Nat.div_add_mod k p
            linarith
        · refine ⟨B, k - p * B, le_rfl, ?_, ?_⟩
          · have hge : p * (B + 1) ≤ k := by
              have : B + 1 ≤ k / p := by omega
              calc p * (B + 1) ≤ p * (k / p) := Nat.mul_le_mul_left p this
                _ ≤ k := Nat.mul_div_le k p
            omega
          · have hge : p * B ≤ k := by
              have : B ≤ k / p := by omega
              calc p * B ≤ p * (k / p) := Nat.mul_le_mul_left p this
                _ ≤ k := Nat.mul_div_le k p
            have : k - p * B + B * p = k := by
              have hmul : B * p = p * B := mul_comm B p
              omega
            exact this
      obtain ⟨q, r, hqB, hrS, hkr⟩ := hqr
      obtain ⟨s1, hs1sub, hs1sum⟩ := hprac_b.2 q hqB
      obtain ⟨s2, hs2sub, hs2sum⟩ := ha.2 r hrS
      refine ⟨s2 ∪ s1.image (· * p), ?_, ?_⟩
      · rw [hdiv]
        exact Finset.union_subset_union hs2sub (Finset.image_subset_image hs1sub)
      · have hdisj' : Disjoint s2 (s1.image (· * p)) :=
          Disjoint.mono hs2sub (Finset.image_subset_image hs1sub) hdisj
        rw [Finset.sum_union hdisj', Finset.sum_image (fun _ _ _ _ h => hinj h),
          ← Finset.sum_mul, hs2sum, hs1sum, hkr]

private def stripPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, rem, _, e, g => (rem, e, g)
  | fuel + 1, rem, p, e, g =>
      if rem % p == 0 then stripPowAux fuel (rem / p) p (e + 1) (1 + p * g)
      else (rem, e, g)

private lemma stripPowAux_spec : ∀ fuel rem p e g,
    g = geomSum p e →
    let r := stripPowAux fuel rem p e g
    r.1 * p ^ r.2.1 = rem * p ^ e ∧ r.2.2 = geomSum p r.2.1
  | 0, _, _, _, _, hg => ⟨rfl, hg⟩
  | fuel + 1, rem, p, e, g, hg => by
      simp only [stripPowAux]
      split_ifs with h
      · have hdvd : p ∣ rem := Nat.dvd_of_mod_eq_zero (by simpa using h)
        have ih := stripPowAux_spec fuel (rem / p) p (e + 1) (1 + p * g) (by simp [geomSum, hg])
        refine ⟨?_, ih.2⟩
        calc (stripPowAux fuel (rem / p) p (e + 1) (1 + p * g)).1 *
              p ^ (stripPowAux fuel (rem / p) p (e + 1) (1 + p * g)).2.1
            = (rem / p) * p ^ (e + 1) := ih.1
          _ = (rem / p * p) * p ^ e := by rw [pow_succ', ← mul_assoc]
          _ = rem * p ^ e := by rw [Nat.div_mul_cancel hdvd]
      · exact ⟨rfl, hg⟩

private def checkPracLoop : List ℕ → ℕ → ℕ → Bool
  | [], rem, sig => rem == 1 || (80 ≤ rem && rem ≤ sig + 1 && isPrime6000 rem)
  | p :: ps, rem, sig =>
      if rem % p == 0 then
        if p ≤ sig + 1 then
          let r := stripPowAux 13 rem p 0 1
          checkPracLoop ps r.1 (sig * r.2.2)
        else false
      else checkPracLoop ps rem sig

private def ValidPrimes (lb : ℕ) : List ℕ → Prop
  | [] => lb = 80
  | p :: ps => p.Prime ∧ lb ≤ p ∧ ValidPrimes (p + 1) ps

private lemma sp79_valid : ValidPrimes 2 sp79 := by
  unfold sp79
  repeat (first | exact rfl | refine ⟨by decide, by decide, ?_⟩)

private lemma checkPracLoop_sound :
    ∀ (ps : List ℕ) (lb rem sig acc : ℕ),
      ValidPrimes lb ps →
      OMA.S_oeis_a209315.Practical acc →
      sig = ∑ d ∈ acc.divisors, d →
      (∀ q, q.Prime → q ∣ acc → q < lb) →
      acc * rem ≤ 6000 →
      checkPracLoop ps rem sig = true →
      OMA.S_oeis_a209315.Practical (acc * rem)
  | [], lb, rem, sig, acc, hv, hacc, hsig, hbnd, hle6, hok => by
      have hlb : lb = 80 := hv
      simp only [checkPracLoop, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hok
      rcases hok with rfl | ⟨⟨h80, hle⟩, hpr⟩
      · simpa using hacc
      · have hrem6 : rem ≤ 6000 := by
          have : 1 * rem ≤ acc * rem := Nat.mul_le_mul_right rem hacc.1
          omega
        have hprime : rem.Prime := isPrime6000_sound hrem6 hpr
        have hnd : ¬ rem ∣ acc := by
          intro hdvd
          have := hbnd rem hprime hdvd
          omega
        have hle' : rem ≤ (∑ d ∈ acc.divisors, d) + 1 := by rw [← hsig]; exact hle
        simpa using (practical_mul_prime_pow hacc hprime hnd hle' 1).1
  | p :: ps, lb, rem, sig, acc, hv, hacc, hsig, hbnd, hle6, hok => by
      obtain ⟨hp, hlbp, hv'⟩ := hv
      simp only [checkPracLoop] at hok
      split_ifs at hok with hmod hple
      · have hnd : ¬ p ∣ acc := by
          intro hdvd
          have := hbnd p hp hdvd
          omega
        have hple' : p ≤ (∑ d ∈ acc.divisors, d) + 1 := by rw [← hsig]; exact hple
        have hspec := stripPowAux_spec 13 rem p 0 1 rfl
        set r := stripPowAux 13 rem p 0 1
        have hrem_eq : r.1 * p ^ r.2.1 = rem := by simpa using hspec.1
        have hg_eq : r.2.2 = geomSum p r.2.1 := hspec.2
        obtain ⟨hacc', hsig'⟩ := practical_mul_prime_pow hacc hp hnd hple' r.2.1
        have hsig'' : sig * r.2.2 = ∑ d ∈ (acc * p ^ r.2.1).divisors, d := by
          rw [hsig', hsig, hg_eq]
        have hbnd' : ∀ q, q.Prime → q ∣ acc * p ^ r.2.1 → q < p + 1 := by
          intro q hq hdvd
          rcases hq.dvd_mul.mp hdvd with hqa | hqp
          · have := hbnd q hq hqa; omega
          · have hqp' : q ∣ p := hq.dvd_of_dvd_pow hqp
            have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp'
            omega
        have hmul_eq : acc * p ^ r.2.1 * r.1 = acc * rem := by
          rw [← hrem_eq]; ring
        have hle6' : acc * p ^ r.2.1 * r.1 ≤ 6000 := by rw [hmul_eq]; exact hle6
        have hres := checkPracLoop_sound ps (p + 1) r.1 (sig * r.2.2) (acc * p ^ r.2.1)
          hv' hacc' hsig'' hbnd' hle6' hok
        rwa [hmul_eq] at hres
      · have hbnd' : ∀ q, q.Prime → q ∣ acc → q < p + 1 := by
          intro q hq hdvd; have := hbnd q hq hdvd; omega
        exact checkPracLoop_sound ps (p + 1) rem sig acc hv' hacc hsig hbnd' hle6 hok

private def checkPractical (m : ℕ) : Bool :=
  decide (0 < m) && checkPracLoop sp79 m 1

private lemma checkPractical_sound {m : ℕ} (hm : m ≤ 6000) (h : checkPractical m = true) :
    OMA.S_oeis_a209315.Practical m := by
  simp only [checkPractical, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : ∑ d ∈ (1 : ℕ).divisors, d = 1 := by decide
  have hbnd : ∀ q, q.Prime → q ∣ 1 → q < 2 := by
    intro q hq hdvd
    have := Nat.eq_one_of_dvd_one hdvd
    exact absurd this hq.ne_one
  have hres := checkPracLoop_sound sp79 2 m 1 1 sp79_valid practical_one h1.symm hbnd (by simpa using hm) h.2
  simpa using hres

private def checkOne (n p : ℕ) : Bool :=
  decide (p + 1 ≤ 2 * n) && decide (2 * n - 1 - p ≤ 6000) &&
  isPrime6000 p && isPrime6000 (2 * n - 1 - p - p) &&
  checkPractical (2 * n - 1 - p)

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n0, p :: rest => checkOne n0 p && checkChunk (n0 + 1) rest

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
    (i : ℕ) (hi : i < L.length) {n : ℕ} (hn : n0 + i = n) (hn3000 : n ≤ 3000) :
    0 < OMA.S_oeis_a209315.a n := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨hle, hqle⟩, hp⟩, hqp⟩, hprac⟩ := h1
  let p := L[i]
  let q := 2 * n - 1 - p
  have hp_prime : p.Prime := isPrime6000_sound (by omega) hp
  have hqp_prime : (q - p).Prime := isPrime6000_sound (by omega) hqp
  have hq_prac : OMA.S_oeis_a209315.Practical q := checkPractical_sound hqle hprac
  have hP : OMA.S_oeis_a209315.P n p q := ⟨by omega, hq_prac, hp_prime, hqp_prime⟩
  have hfin : {t : ℕ × ℕ | OMA.S_oeis_a209315.P n t.1 t.2}.Finite := by
    refine ((Set.finite_lt_nat (2 * n)).prod (Set.finite_lt_nat (2 * n))).subset ?_
    rintro ⟨a, b⟩ hab
    have heq : a + b + 1 = 2 * n := hab.1
    show a < 2 * n ∧ b < 2 * n
    omega
  exact (Set.ncard_pos hfin).mpr ⟨(p, q), hP⟩

private def ch0 : List ℕ := [5, 3, 5, 3, 7, 7, 5, 7, 5, 3, 7, 11, 5, 3, 13, 5, 13, 11, 5, 7, 17, 3, 7, 23, 11, 3, 5, 5, 7, 11, 5, 13, 17, 5, 7, 7, 5, 19, 5, 11, 7, 19, 11, 3, 17, 3, 13, 7, 5, 3, 5, 11, 31, 11, 29, 7, 29, 11, 13, 23, 5, 13, 29, 3, 19, 19, 5, 7, 13, 23, 13, 31, 5, 3, 53, 5, 19, 11, 5, 13, 37, 3, 37, 23, 17, 7, 13, 41, 13, 19, 17, 3, 5, 3, 7, 7, 5, 7, 17, 11, 13, 11, 5, 13, 17, 17, 19, 71, 5, 19, 13, 5, 7, 23, 11, 7, 29, 11, 13, 31, 17, 31, 5, 3, 13, 43, 29, 7]
private lemma ok0 : checkChunk 9 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [17, 3, 7, 19, 5, 3, 29, 23, 13, 11, 5, 7, 17, 11, 31, 23, 11, 7, 29, 17, 37, 11, 5, 13, 41, 3, 31, 7, 23, 7, 13, 11, 13, 31, 5, 3, 37, 5, 19, 47, 11, 3, 5, 11, 61, 23, 17, 7, 5, 11, 13, 11, 47, 31, 17, 5, 37, 7, 5, 61, 13, 3, 7, 31, 11, 3, 13, 17, 13, 11, 17, 7, 17, 5, 31, 7, 29, 13, 61, 11, 37, 19, 29, 19, 41, 11, 13, 7, 41, 31, 5, 23, 7, 19, 11, 3, 17, 3, 13, 7, 5, 7, 17, 11, 19, 43, 23, 19, 13, 29, 7, 19, 17, 19, 5, 23, 19, 43, 5, 31, 13, 3, 7, 43, 11, 37, 13, 47]
private lemma ok1 : checkChunk 137 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [19, 11, 5, 7, 17, 53, 19, 11, 23, 3, 29, 5, 31, 23, 5, 19, 29, 3, 37, 23, 11, 31, 13, 17, 7, 19, 5, 3, 41, 83, 13, 11, 23, 19, 17, 11, 7, 23, 17, 7, 89, 17, 13, 7, 5, 3, 61, 3, 13, 7, 5, 7, 13, 11, 37, 19, 11, 13, 29, 3, 73, 71, 5, 7, 13, 29, 31, 23, 17, 7, 53, 5, 7, 31, 17, 13, 37, 3, 13, 7, 23, 7, 53, 11, 7, 19, 5, 13, 173, 3, 13, 67, 11, 19, 13, 5, 19, 23, 41, 13, 113, 11, 7, 31, 23, 3, 41, 17, 31, 7, 5, 37, 13, 11, 7, 59, 5, 3, 37, 17, 13, 31, 17, 7, 17, 11, 31, 83]
private lemma ok2 : checkChunk 265 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [17, 7, 53, 11, 37, 11, 5, 19, 41, 3, 61, 23, 11, 19, 13, 3, 37, 59, 5, 7, 41, 29, 73, 11, 5, 3, 5, 41, 61, 11, 17, 19, 109, 11, 13, 23, 17, 19, 61, 3, 73, 7, 5, 7, 5, 11, 7, 11, 11, 3, 73, 5, 31, 31, 5, 7, 17, 11, 19, 23, 23, 43, 13, 29, 13, 19, 5, 19, 41, 23, 7, 59, 5, 61, 13, 53, 13, 43, 11, 7, 17, 47, 19, 71, 17, 37, 5, 41, 37, 11, 29, 7, 41, 47, 13, 23, 5, 13, 61, 3, 19, 67, 53, 7, 13, 29, 7, 31, 17, 3, 109, 89, 19, 151, 23, 31, 17, 5, 37, 23, 17, 3, 5, 5, 7, 11, 23, 3]
private lemma ok3 : checkChunk 393 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [5, 11, 13, 7, 5, 19, 17, 11, 13, 19, 5, 7, 41, 3, 19, 31, 17, 31, 13, 23, 31, 43, 59, 37, 53, 11, 37, 31, 5, 19, 109, 3, 61, 7, 29, 7, 13, 11, 7, 83, 17, 3, 37, 5, 13, 11, 5, 13, 17, 5, 19, 23, 11, 19, 29, 11, 31, 67, 17, 31, 61, 23, 31, 7, 41, 31, 173, 23, 7, 31, 5, 43, 41, 3, 13, 31, 53, 7, 13, 23, 109, 43, 17, 3, 61, 41, 13, 11, 47, 3, 17, 5, 37, 23, 29, 7, 73, 3, 7, 23, 89, 3, 29, 5, 31, 11, 11, 13, 17, 5, 19, 23, 17, 19, 53, 11, 43, 127, 23, 31, 97, 3, 13, 47, 29, 31, 5, 23]
private lemma ok4 : checkChunk 521 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [7, 11, 5, 3, 101, 5, 13, 11, 11, 13, 5, 59, 19, 11, 23, 67, 13, 5, 7, 19, 5, 19, 29, 11, 13, 59, 23, 31, 37, 29, 37, 71, 17, 31, 53, 23, 43, 71, 23, 7, 5, 3, 31, 11, 41, 7, 101, 5, 13, 79, 47, 13, 41, 11, 19, 107, 5, 19, 53, 47, 67, 19, 11, 7, 53, 23, 61, 71, 5, 31, 137, 29, 37, 71, 59, 7, 41, 11, 13, 47, 5, 3, 5, 5, 7, 179, 5, 19, 17, 11, 13, 23, 5, 97, 13, 3, 19, 19, 5, 7, 13, 3, 31, 7, 17, 7, 5, 11, 13, 11, 17, 19, 17, 47, 7, 23, 29, 19, 37, 23, 7, 43, 5, 31, 61, 29, 13, 31]
private lemma ok5 : checkChunk 649 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [5, 37, 17, 5, 31, 67, 11, 7, 29, 11, 7, 71, 17, 13, 41, 17, 31, 19, 5, 79, 53, 83, 7, 59, 11, 3, 37, 59, 13, 251, 17, 31, 17, 83, 31, 151, 29, 3, 5, 11, 13, 11, 5, 19, 17, 3, 13, 23, 11, 19, 13, 17, 19, 19, 41, 13, 41, 29, 31, 7, 23, 3, 5, 5, 7, 43, 11, 37, 89, 11, 13, 71, 17, 3, 37, 3, 67, 7, 71, 37, 73, 23, 67, 179, 11, 7, 29, 17, 73, 11, 5, 7, 37, 3, 61, 23, 23, 7, 13, 29, 43, 59, 17, 19, 89, 47, 73, 7, 5, 31, 13, 11, 97, 19, 11, 43, 89, 5, 61, 151, 17, 3, 5, 5, 7, 67, 11, 37]
private lemma ok6 : checkChunk 777 ch6 = true := by decide
private lemma len6 : ch6.length = 128 := by decide
private def ch7 : List ℕ := [73, 5, 13, 47, 17, 43, 61, 17, 19, 59, 23, 61, 113, 29, 7, 19, 5, 61, 109, 23, 13, 31, 47, 61, 17, 29, 37, 43, 17, 67, 29, 41, 13, 83, 5, 73, 61, 3, 37, 7, 29, 97, 13, 47, 37, 11, 11, 13, 17, 3, 19, 11, 23, 7, 97, 29, 7, 23, 89, 7, 29, 71, 13, 31, 29, 3, 5, 71, 37, 43, 41, 19, 53, 3, 13, 23, 41, 31, 29, 17, 19, 11, 53, 31, 73, 3, 37, 47, 17, 7, 5, 59, 43, 11, 23, 139, 281, 3, 37, 7, 11, 31, 13, 41, 7, 43, 5, 13, 73, 17, 13, 7, 17, 19, 13, 11, 31, 83, 17, 37, 89, 11, 7, 31, 29, 31, 37, 5]
private lemma ok7 : checkChunk 905 ch7 = true := by decide
private lemma len7 : ch7.length = 128 := by decide
private def ch8 : List ℕ := [13, 19, 29, 61, 97, 3, 7, 31, 41, 43, 37, 17, 31, 11, 5, 7, 17, 41, 31, 151, 47, 19, 61, 11, 7, 43, 17, 19, 41, 17, 13, 7, 23, 31, 53, 11, 13, 139, 29, 31, 17, 5, 19, 31, 11, 13, 29, 3, 31, 83, 41, 7, 13, 29, 31, 19, 17, 19, 101, 23, 43, 59, 5, 31, 293, 17, 67, 23, 11, 61, 229, 23, 103, 131, 5, 31, 89, 29, 7, 47, 11, 7, 73, 5, 13, 251, 17, 13, 241, 3, 19, 47, 5, 7, 173, 47, 7, 19, 5, 13, 89, 23, 13, 71, 11, 19, 37, 29, 19, 107, 17, 7, 89, 11, 13, 7, 29, 3, 61, 3, 97, 7, 29, 7, 13, 11, 37, 19]
private lemma ok8 : checkChunk 1033 ch8 = true := by decide
private lemma len8 : ch8.length = 128 := by decide
private def ch9 : List ℕ := [17, 13, 29, 17, 61, 11, 11, 13, 97, 29, 37, 23, 83, 7, 53, 29, 43, 59, 5, 103, 61, 3, 13, 47, 29, 19, 13, 53, 67, 11, 5, 3, 17, 47, 139, 151, 41, 3, 29, 5, 79, 11, 11, 7, 29, 11, 37, 127, 17, 19, 41, 3, 7, 19, 29, 19, 41, 23, 7, 31, 29, 3, 37, 5, 13, 31, 41, 7, 17, 11, 19, 23, 47, 37, 5, 41, 13, 43, 47, 19, 17, 3, 37, 7, 11, 7, 13, 11, 19, 59, 17, 43, 41, 59, 31, 47, 5, 19, 53, 23, 37, 23, 29, 43, 89, 47, 37, 71, 17, 31, 41, 83, 7, 83, 5, 67, 5, 3, 7, 59, 5, 3, 13, 5, 13, 11, 11, 13]
private lemma ok9 : checkChunk 1161 ch9 = true := by decide
private lemma len9 : ch9.length = 128 := by decide
private def ch10 : List ℕ := [17, 29, 19, 31, 23, 103, 29, 17, 31, 19, 23, 61, 101, 23, 13, 7, 29, 31, 37, 11, 13, 71, 41, 73, 193, 3, 19, 7, 41, 7, 89, 11, 31, 11, 53, 7, 73, 47, 61, 23, 5, 13, 61, 3, 37, 167, 5, 7, 13, 29, 67, 79, 17, 3, 53, 47, 79, 67, 5, 31, 17, 11, 61, 23, 17, 7, 5, 11, 7, 11, 17, 13, 17, 17, 19, 7, 23, 127, 13, 29, 37, 59, 5, 7, 17, 3, 19, 31, 17, 3, 13, 5, 31, 11, 29, 7, 41, 11, 37, 23, 5, 19, 37, 47, 97, 83, 29, 7, 41, 23, 43, 71, 17, 3, 53, 47, 73, 11, 5, 7, 73, 11, 61, 23, 11, 13, 13, 17]
private lemma ok10 : checkChunk 1289 ch10 = true := by decide
private lemma len10 : ch10.length = 128 := by decide
private def ch11 : List ℕ := [61, 19, 17, 19, 89, 3, 13, 7, 29, 7, 193, 11, 7, 59, 5, 3, 137, 5, 13, 71, 11, 19, 17, 23, 19, 23, 41, 43, 89, 29, 7, 151, 47, 19, 41, 3, 43, 107, 11, 7, 13, 3, 19, 59, 17, 3, 109, 47, 13, 11, 71, 19, 17, 11, 61, 23, 29, 19, 5, 47, 13, 139, 53, 31, 17, 3, 13, 7, 41, 7, 5, 11, 7, 11, 5, 7, 41, 17, 13, 47, 11, 13, 29, 23, 19, 43, 17, 19, 41, 29, 37, 7, 113, 31, 5, 53, 43, 59, 5, 31, 17, 59, 13, 71, 137, 3, 37, 5, 13, 107, 17, 73, 17, 71, 19, 47, 23, 79, 29, 5, 31, 59, 5, 19, 41, 11, 43, 127]
private lemma ok11 : checkChunk 1417 ch11 = true := by decide
private lemma len11 : ch11.length = 128 := by decide
private def ch12 : List ℕ := [11, 67, 13, 17, 37, 19, 41, 7, 89, 29, 13, 11, 17, 13, 17, 41, 19, 43, 23, 19, 113, 11, 61, 167, 29, 139, 61, 11, 13, 179, 41, 31, 17, 23, 37, 59, 41, 13, 157, 59, 73, 131, 5, 43, 137, 29, 31, 23, 53, 109, 53, 5, 13, 179, 5, 31, 41, 11, 7, 127, 11, 61, 13, 17, 13, 19, 17, 3, 257, 3, 13, 7, 83, 139, 17, 5, 37, 163, 29, 13, 29, 11, 67, 239, 89, 3, 5, 23, 31, 19, 5, 7, 53, 11, 13, 31, 5, 97, 61, 53, 103, 191, 17, 19, 137, 23, 67, 23, 71, 3, 5, 47, 73, 67, 5, 139, 101, 5, 13, 7, 11, 37, 5, 3, 7, 19, 11, 43]
private lemma ok12 : checkChunk 1545 ch12 = true := by decide
private lemma len12 : ch12.length = 128 := by decide
private def ch13 : List ℕ := [13, 17, 73, 19, 5, 157, 13, 29, 7, 31, 11, 19, 89, 5, 7, 31, 17, 61, 37, 83, 19, 7, 23, 31, 61, 3, 13, 19, 41, 37, 17, 23, 43, 11, 11, 13, 29, 3, 37, 31, 17, 7, 29, 29, 13, 103, 53, 109, 41, 41, 37, 7, 29, 19, 53, 11, 103, 43, 59, 7, 73, 17, 61, 71, 5, 3, 5, 11, 37, 11, 83, 19, 73, 11, 13, 23, 17, 19, 101, 17, 7, 67, 5, 31, 97, 29, 13, 79, 11, 3, 109, 29, 19, 31, 101, 37, 37, 3, 37, 7, 17, 7, 29, 11, 13, 19, 5, 73, 241, 3, 13, 67, 5, 7, 13, 23, 109, 19, 11, 13, 113, 3, 61, 31, 5, 7, 13, 29]
private lemma ok13 : checkChunk 1673 ch13 = true := by decide
private lemma len13 : ch13.length = 128 := by decide
private def ch14 : List ℕ := [31, 43, 17, 7, 73, 41, 43, 79, 5, 19, 37, 5, 127, 43, 11, 19, 113, 47, 7, 103, 29, 3, 37, 17, 61, 67, 5, 37, 17, 11, 61, 23, 11, 37, 61, 17, 7, 67, 17, 31, 181, 3, 13, 7, 23, 37, 173, 29, 37, 59, 5, 3, 97, 17, 19, 127, 41, 3, 37, 23, 31, 11, 59, 67, 5, 11, 7, 151, 47, 19, 41, 5, 127, 7, 5, 79, 13, 11, 19, 151, 11, 43, 13, 17, 73, 19, 23, 37, 53, 41, 31, 7, 23, 43, 5, 11, 13, 43, 53, 19, 17, 3, 13, 7, 59, 67, 5, 23, 73, 11, 41, 31, 101, 47, 13, 31, 5, 7, 29, 23, 19, 67, 11, 7, 41, 29, 37, 47]
private lemma ok14 : checkChunk 1801 ch14 = true := by decide
private lemma len14 : ch14.length = 128 := by decide
private def ch15 : List ℕ := [17, 19, 61, 47, 31, 67, 89, 37, 73, 11, 7, 103, 17, 43, 173, 17, 13, 19, 23, 7, 89, 5, 61, 103, 29, 13, 109, 11, 73, 107, 47, 19, 181, 3, 31, 23, 41, 67, 13, 29, 37, 131, 5, 7, 41, 47, 13, 31, 5, 13, 5, 53, 19, 43, 17, 19, 193, 101, 13, 23, 17, 31, 29, 47, 37, 67, 11, 31, 41, 53, 37, 151, 17, 7, 29, 3, 31, 11, 23, 67, 97, 71, 37, 47, 29, 7, 53, 5, 7, 59, 5, 13, 37, 11, 13, 79, 23, 19, 53, 179, 67, 211, 5, 3, 61, 89, 73, 11, 23, 43, 29, 29, 31, 83, 29, 7, 41, 17, 37, 47, 23, 3, 5, 23, 13, 7, 5, 19]
private lemma ok15 : checkChunk 1929 ch15 = true := by decide
private lemma len15 : ch15.length = 128 := by decide
private def ch16 : List ℕ := [17, 11, 13, 23, 5, 67, 37, 53, 103, 71, 17, 31, 137, 3, 7, 7, 17, 7, 5, 11, 13, 11, 23, 43, 17, 3, 37, 7, 29, 79, 37, 41, 19, 43, 41, 3, 89, 29, 31, 31, 17, 19, 53, 23, 61, 23, 47, 67, 149, 179, 37, 71, 59, 43, 41, 11, 67, 47, 5, 7, 53, 107, 13, 179, 11, 13, 109, 23, 19, 11, 5, 7, 157, 3, 61, 23, 17, 3, 5, 5, 7, 11, 17, 13, 101, 11, 13, 23, 23, 19, 5, 11, 7, 139, 29, 3, 17, 17, 19, 11, 41, 31, 17, 29, 31, 83, 41, 37, 29, 101, 61, 23, 5, 163, 29, 3, 211, 47, 59, 31, 13, 3, 37, 59, 11, 7, 13, 47]
private lemma ok16 : checkChunk 2057 ch16 = true := by decide
private lemma len16 : ch16.length = 128 := by decide
private def ch17 : List ℕ := [79, 59, 5, 19, 233, 11, 61, 43, 11, 7, 89, 17, 61, 83, 17, 31, 137, 3, 73, 67, 41, 19, 101, 59, 67, 79, 29, 7, 281, 3, 19, 11, 5, 7, 37, 71, 151, 23, 53, 19, 29, 5, 31, 191, 5, 19, 61, 11, 37, 47, 23, 7, 73, 59, 13, 139, 17, 31, 61, 23, 109, 67, 5, 7, 17, 71, 19, 23, 41, 7, 29, 179, 31, 251, 5, 19, 97, 41, 37, 127, 5, 7, 293, 11, 37, 59, 17, 31, 193, 137, 13, 71, 17, 19, 137, 5, 7, 83, 29, 43, 61, 11, 13, 31, 167, 43, 37, 71, 31, 107, 53, 37, 241, 41, 7, 179, 41, 3, 29, 5, 73, 131, 5, 61, 17, 11, 19, 31]
private lemma ok17 : checkChunk 2185 ch17 = true := by decide
private lemma len17 : ch17.length = 128 := by decide
private def ch18 : List ℕ := [17, 3, 53, 41, 43, 43, 17, 79, 97, 3, 181, 103, 5, 7, 5, 47, 7, 11, 5, 7, 41, 5, 13, 7, 11, 13, 13, 29, 19, 43, 23, 7, 113, 47, 7, 23, 17, 13, 29, 23, 7, 43, 23, 19, 73, 29, 13, 79, 29, 37, 61, 83, 43, 67, 41, 3, 17, 3, 79, 7, 41, 7, 13, 11, 103, 131, 17, 19, 29, 71, 7, 47, 83, 19, 41, 23, 37, 79, 11, 31, 53, 29, 19, 31, 5, 37, 37, 101, 61, 83, 101, 7, 73, 5, 7, 79, 17, 3, 89, 5, 19, 227, 23, 7, 17, 11, 19, 23, 5, 13, 29, 17, 31, 151, 47, 19, 97, 23, 31, 23, 17, 3, 109, 41, 37, 139, 47, 31]
private lemma ok18 : checkChunk 2313 ch18 = true := by decide
private lemma len18 : ch18.length = 128 := by decide
private def ch19 : List ℕ := [41, 3, 67, 47, 29, 7, 53, 47, 13, 11, 71, 7, 17, 23, 61, 11, 41, 19, 157, 5, 61, 23, 11, 67, 29, 11, 73, 71, 17, 103, 349, 3, 73, 7, 113, 7, 137, 11, 7, 71, 5, 3, 181, 17, 13, 31, 167, 19, 17, 11, 31, 23, 17, 7, 29, 11, 13, 11, 5, 31, 17, 5, 37, 7, 11, 19, 13, 23, 37, 79, 5, 7, 41, 29, 13, 31, 11, 13, 53, 23, 19, 43, 23, 79, 89, 29, 61, 127, 17, 19, 5, 47, 67, 67, 29, 31, 17, 53, 37, 139, 11, 103, 197, 5, 19, 107, 17, 7, 37, 11, 31, 47, 23, 3, 5, 71, 13, 19, 5, 19, 17, 11, 13, 7, 5, 61, 13, 11]
private lemma ok19 : checkChunk 2441 ch19 = true := by decide
private lemma len19 : ch19.length = 128 := by decide
private def ch20 : List ℕ := [67, 19, 11, 31, 89, 17, 73, 167, 17, 67, 5, 23, 31, 43, 29, 7, 73, 47, 13, 191, 29, 13, 61, 53, 19, 83, 5, 109, 13, 3, 13, 103, 17, 3, 13, 5, 61, 11, 47, 13, 97, 5, 37, 71, 23, 19, 29, 11, 31, 67, 5, 3, 5, 5, 7, 47, 11, 7, 53, 11, 13, 11, 17, 13, 17, 3, 19, 79, 23, 19, 109, 23, 67, 47, 29, 7, 193, 41, 61, 31, 59, 19, 37, 3, 13, 59, 71, 7, 113, 3, 7, 19, 71, 13, 89, 23, 79, 11, 5, 31, 17, 29, 31, 23, 89, 7, 101, 59, 61, 467, 17, 13, 41, 83, 109, 47, 23, 31, 13, 47, 37, 59, 101, 37, 17, 137, 43, 79]
private lemma ok20 : checkChunk 2569 ch20 = true := by decide
private lemma len20 : ch20.length = 128 := by decide
private def ch21 : List ℕ := [83, 67, 37, 59, 61, 83, 29, 7, 89, 101, 13, 103, 5, 19, 157, 5, 13, 59, 5, 7, 197, 11, 19, 71, 17, 3, 13, 107, 31, 19, 53, 31, 89, 5, 37, 7, 11, 13, 13, 11, 61, 19, 17, 19, 41, 23, 7, 47, 29, 37, 5, 23, 7, 11, 11, 13, 17, 3, 19, 151, 5, 7, 5, 41, 61, 11, 47, 67, 29, 41, 13, 47, 17, 19, 29, 53, 7, 107, 11, 79, 41, 17, 13, 59, 17, 43, 61, 5, 19, 67, 5, 37, 73, 11, 31, 71, 41, 7, 101, 5, 31, 107, 17, 13, 97, 17, 37, 107, 23, 67, 113, 29, 67, 19, 59, 61, 113, 89, 19, 31, 5, 67, 37, 29, 61, 43, 59, 37]
private lemma ok21 : checkChunk 2697 ch21 = true := by decide
private lemma len21 : ch21.length = 128 := by decide
private def ch22 : List ℕ := [149, 41, 67, 223, 17, 3, 5, 47, 37, 167, 5, 7, 17, 11, 13, 79, 11, 7, 181, 17, 19, 11, 5, 19, 97, 3, 31, 7, 11, 7, 13, 11, 37, 31, 17, 31, 37, 3, 37, 43, 41, 7, 37, 23, 13, 19, 29, 3, 61, 5, 79, 31, 53, 31, 37, 59, 61, 23, 41, 97, 29, 11, 31, 271, 17, 19, 61, 23, 73, 19, 113, 67, 73, 23, 73, 31, 5, 31, 149, 29, 13, 31, 17, 7, 17, 41, 7, 43, 17, 3, 89, 71, 13, 11, 5, 19, 17, 11, 31, 23, 29, 19, 13, 3, 7, 19, 5, 7, 13, 59, 13, 151, 17, 67, 97, 5, 7, 31, 29, 13, 89, 5, 7, 7, 23, 19, 61, 3]
private lemma ok22 : checkChunk 2825 ch22 = true := by decide
private lemma len22 : ch22.length = 128 := by decide
private def ch23 : List ℕ := [19, 19, 29, 7, 17, 29, 37, 19, 41, 37, 29, 23, 13, 31, 5, 19, 17, 59, 19, 23, 59, 43, 13, 47, 13, 67, 17, 31, 41, 41, 13, 199, 89, 139, 53, 11, 37, 59, 29, 43, 89, 3, 61, 71, 71, 67, 5, 23]
private lemma ok23 : checkChunk 2953 ch23 = true := by decide
private lemma len23 : ch23.length = 48 := by decide

theorem h1 : OMA.R_oeis_a209315_R1.H1 := by
  intro n h8 h3000
  have hq : (n - 9) / 128 < 24 := by omega
  generalize hk : (n - 9) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 9 ch0 ok0 (n - 9) (by rw [len0]; omega) (by omega) h3000
  · exact solve_chunk 137 ch1 ok1 (n - 137) (by rw [len1]; omega) (by omega) h3000
  · exact solve_chunk 265 ch2 ok2 (n - 265) (by rw [len2]; omega) (by omega) h3000
  · exact solve_chunk 393 ch3 ok3 (n - 393) (by rw [len3]; omega) (by omega) h3000
  · exact solve_chunk 521 ch4 ok4 (n - 521) (by rw [len4]; omega) (by omega) h3000
  · exact solve_chunk 649 ch5 ok5 (n - 649) (by rw [len5]; omega) (by omega) h3000
  · exact solve_chunk 777 ch6 ok6 (n - 777) (by rw [len6]; omega) (by omega) h3000
  · exact solve_chunk 905 ch7 ok7 (n - 905) (by rw [len7]; omega) (by omega) h3000
  · exact solve_chunk 1033 ch8 ok8 (n - 1033) (by rw [len8]; omega) (by omega) h3000
  · exact solve_chunk 1161 ch9 ok9 (n - 1161) (by rw [len9]; omega) (by omega) h3000
  · exact solve_chunk 1289 ch10 ok10 (n - 1289) (by rw [len10]; omega) (by omega) h3000
  · exact solve_chunk 1417 ch11 ok11 (n - 1417) (by rw [len11]; omega) (by omega) h3000
  · exact solve_chunk 1545 ch12 ok12 (n - 1545) (by rw [len12]; omega) (by omega) h3000
  · exact solve_chunk 1673 ch13 ok13 (n - 1673) (by rw [len13]; omega) (by omega) h3000
  · exact solve_chunk 1801 ch14 ok14 (n - 1801) (by rw [len14]; omega) (by omega) h3000
  · exact solve_chunk 1929 ch15 ok15 (n - 1929) (by rw [len15]; omega) (by omega) h3000
  · exact solve_chunk 2057 ch16 ok16 (n - 2057) (by rw [len16]; omega) (by omega) h3000
  · exact solve_chunk 2185 ch17 ok17 (n - 2185) (by rw [len17]; omega) (by omega) h3000
  · exact solve_chunk 2313 ch18 ok18 (n - 2313) (by rw [len18]; omega) (by omega) h3000
  · exact solve_chunk 2441 ch19 ok19 (n - 2441) (by rw [len19]; omega) (by omega) h3000
  · exact solve_chunk 2569 ch20 ok20 (n - 2569) (by rw [len20]; omega) (by omega) h3000
  · exact solve_chunk 2697 ch21 ok21 (n - 2697) (by rw [len21]; omega) (by omega) h3000
  · exact solve_chunk 2825 ch22 ok22 (n - 2825) (by rw [len22]; omega) (by omega) h3000
  · exact solve_chunk 2953 ch23 ok23 (n - 2953) (by rw [len23]; omega) (by omega) h3000

end OeisA209315R1H1

theorem OMA.solution : OMA.R_oeis_a209315_R1.H1 := OeisA209315R1H1.h1
