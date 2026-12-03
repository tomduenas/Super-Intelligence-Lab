import OMAReductions.R_oeis_a237168_R1

namespace OeisA237168R1H1

set_option maxRecDepth 4000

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

private def goodP : List ℕ := [7, 11, 13, 17, 37, 41, 53, 61, 97, 151, 181, 197, 227, 233, 251, 269, 277, 397, 433, 457, 487, 541, 557, 593, 743]

private def checkGoodP : Bool :=
  goodP.all fun p =>
    decide (p ≤ 6000) && isPrime6000 p &&
    decide (Nat.totient (p + 1) + 1 ≤ 6000) &&
    isPrime6000 (Nat.totient (p + 1) - 1) &&
    isPrime6000 (Nat.totient (p + 1) + 1)

private lemma checkGoodP_ok : checkGoodP = true := by decide

private lemma goodP_sound {p : ℕ} (hp : p ∈ goodP) :
    p.Prime ∧ (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (p + 1) + 1).Prime := by
  have h := List.all_eq_true.mp checkGoodP_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hple, hpp⟩, htle⟩, htm⟩, htp⟩ := h
  exact ⟨isPrime6000_sound hple hpp, isPrime6000_sound (by omega) htm, isPrime6000_sound htle htp⟩

private def checkOne (n p : ℕ) : Bool :=
  let q := 2 * n - 2 * p - 1
  decide (2 * p + 1 ≤ 2 * n) && decide (q ≤ 6000) &&
  goodP.any (· == p) && isPrime6000 q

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
    (i : ℕ) (hi : i < L.length) {n : ℕ} (hn : n0 + i = n) :
    0 < OMA.S_oeis_a237168.a n := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨hle, hqle⟩, ⟨p', hp', hpeq⟩⟩, hqp⟩ := h1
  rw [hpeq] at hp'
  obtain ⟨hp1, hp2, hp3⟩ := goodP_sound hp'
  let q := 2 * n - 2 * L[i] - 1
  have hP : OMA.S_oeis_a237168.P n L[i] q :=
    ⟨by omega, hp1, isPrime6000_sound hqle hqp, hp2, hp3⟩
  have hfin : {t : ℕ × ℕ | OMA.S_oeis_a237168.P n t.1 t.2}.Finite := by
    refine ((Set.finite_lt_nat (2 * n)).prod (Set.finite_lt_nat (2 * n))).subset ?_
    rintro ⟨a, b⟩ hab
    have heq : 2 * a + b + 1 = 2 * n := hab.1
    show a < 2 * n ∧ b < 2 * n
    omega
  exact (Set.ncard_pos hfin).mpr ⟨(L[i], q), hP⟩

private def ch0 : List ℕ := [7, 7, 11, 7, 7, 11, 7, 11, 11, 7, 7, 17, 13, 7, 11, 7, 7, 11, 7, 11, 11, 7, 11, 17, 7, 7, 17, 13, 7, 11, 7, 7, 11, 37, 7, 11, 7, 13, 11, 7, 11, 17, 13, 7, 17, 7, 7, 11, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 7, 17, 7, 17, 11, 7, 7, 41, 13, 11, 11, 7, 7, 53, 61, 7, 11, 13, 7, 11, 7, 13, 11, 7, 11, 17, 7, 7, 17, 13, 11, 11, 7, 7, 41, 7, 7, 11, 13, 11, 11, 13, 7, 17, 61, 17, 11, 61, 7, 41, 7, 7, 11, 7, 11, 11, 7, 7, 17, 13, 11, 11, 7, 13, 53, 7, 11, 17, 7, 11]
private lemma ok0 : checkChunk 13 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [41, 7, 7, 53, 13, 7, 11, 7, 7, 11, 37, 11, 11, 7, 13, 17, 37, 11, 17, 13, 7, 41, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 7, 17, 61, 7, 11, 37, 13, 11, 7, 7, 17, 7, 11, 11, 7, 11, 53, 13, 7, 17, 13, 7, 11, 37, 7, 11, 7, 13, 11, 7, 11, 17, 13, 7, 17, 7, 17, 11, 37, 7, 197, 13, 41, 11, 7, 7, 53, 61, 11, 11, 7, 7, 41, 97, 7, 11, 7, 13, 11, 7, 11, 17, 13, 7, 17, 7, 7, 11, 7, 11, 11, 13, 11, 17, 7, 17, 17, 151, 7, 41, 7, 37, 11, 61, 7, 41, 7, 61, 11, 7, 11, 53, 13, 11, 17, 7]
private lemma ok1 : checkChunk 141 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [7, 41, 37, 11, 11, 13, 13, 197, 37, 7, 17, 151, 7, 11, 37, 13, 11, 7, 13, 17, 7, 11, 17, 7, 7, 197, 13, 7, 11, 13, 13, 11, 7, 13, 17, 7, 11, 17, 7, 7, 197, 13, 7, 11, 13, 7, 11, 7, 7, 11, 37, 11, 11, 13, 7, 17, 151, 17, 11, 7, 7, 41, 7, 11, 11, 7, 11, 197, 7, 7, 17, 13, 11, 11, 13, 7, 41, 7, 17, 11, 7, 11, 41, 13, 7, 17, 13, 17, 11, 7, 13, 53, 37, 7, 17, 13, 41, 11, 7, 13, 53, 61, 7, 17, 13, 7, 11, 37, 7, 11, 7, 13, 11, 61, 7, 17, 13, 7, 11, 7, 13, 11, 61, 7, 17, 7, 53, 11]
private lemma ok2 : checkChunk 269 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [37, 11, 53, 13, 7, 17, 61, 17, 11, 7, 13, 41, 37, 11, 17, 7, 7, 197, 181, 11, 11, 7, 7, 41, 7, 7, 11, 13, 11, 11, 7, 13, 17, 151, 11, 17, 13, 7, 41, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 7, 17, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 17, 17, 61, 7, 233, 7, 37, 11, 37, 7, 41, 13, 41, 11, 7, 13, 269, 61, 7, 17, 7, 37, 11, 7, 11, 41, 7, 11, 17, 13, 11, 227, 13, 7, 53, 7, 17, 11, 7, 11, 197, 7, 11, 17, 13, 7, 197, 13, 7, 11, 37, 13, 11, 37, 7, 17, 7, 41, 11, 7, 7, 197, 13, 11, 11, 7, 7]
private lemma ok3 : checkChunk 397 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [41, 37, 7, 11, 13, 13, 11, 7, 7, 17, 61, 11, 11, 7, 7, 41, 97, 7, 11, 13, 13, 11, 37, 13, 17, 61, 7, 17, 7, 7, 11, 7, 11, 11, 7, 11, 17, 7, 11, 17, 13, 7, 41, 13, 7, 11, 61, 7, 11, 97, 13, 11, 61, 13, 17, 151, 37, 17, 7, 7, 41, 37, 11, 11, 7, 13, 197, 37, 7, 17, 13, 37, 11, 7, 13, 41, 7, 11, 17, 7, 11, 41, 13, 7, 197, 13, 17, 11, 37, 7, 53, 7, 41, 11, 7, 11, 227, 7, 7, 17, 13, 7, 11, 13, 13, 11, 37, 7, 17, 37, 41, 11, 7, 13, 53, 151, 11, 17, 13, 37, 233, 7, 7, 41, 7, 11, 11, 7]
private lemma ok4 : checkChunk 525 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [7, 53, 13, 7, 11, 7, 7, 11, 7, 11, 11, 13, 11, 17, 7, 7, 17, 61, 7, 11, 13, 13, 11, 37, 13, 17, 37, 41, 17, 37, 37, 269, 433, 37, 41, 7, 37, 41, 7, 11, 41, 7, 11, 197, 13, 7, 53, 13, 17, 11, 61, 13, 41, 61, 7, 17, 97, 61, 11, 7, 13, 53, 61, 11, 17, 13, 7, 251, 7, 7, 11, 7, 11, 11, 7, 11, 17, 13, 7, 17, 7, 7, 11, 97, 7, 11, 13, 13, 11, 37, 7, 17, 61, 41, 11, 7, 7, 233, 7, 7, 11, 7, 11, 11, 7, 11, 17, 13, 11, 17, 7, 17, 41, 61, 11, 41, 7, 53, 41, 181, 7, 197, 13, 61, 11, 37, 7, 53]
private lemma ok5 : checkChunk 653 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [37, 7, 11, 7, 13, 11, 7, 11, 17, 13, 7, 17, 7, 17, 11, 151, 7, 53, 7, 53, 11, 61, 11, 197, 13, 7, 17, 7, 17, 11, 7, 7, 41, 7, 11, 11, 7, 7, 53, 13, 7, 11, 13, 13, 11, 7, 13, 17, 37, 11, 17, 13, 41, 227, 151, 7, 53, 37, 7, 11, 7, 7, 11, 37, 11, 11, 13, 13, 17, 541, 17, 17, 61, 7, 41, 7, 7, 11, 97, 11, 11, 7, 13, 17, 61, 11, 17, 7, 7, 41, 37, 11, 11, 7, 13, 41, 97, 7, 17, 13, 7, 11, 97, 7, 11, 37, 7, 11, 97, 13, 11, 37, 13, 17, 61, 7, 17, 37, 7, 11, 7, 7, 11, 37, 11, 11, 13, 7]
private lemma ok6 : checkChunk 781 ch6 = true := by decide
private lemma len6 : ch6.length = 128 := by decide
private def ch7 : List ℕ := [17, 61, 17, 11, 7, 13, 41, 61, 11, 17, 7, 53, 41, 61, 7, 53, 13, 37, 11, 61, 13, 41, 7, 37, 17, 457, 11, 41, 13, 7, 197, 433, 7, 11, 7, 7, 11, 7, 7, 11, 13, 11, 11, 7, 13, 17, 61, 11, 17, 7, 53, 233, 7, 11, 197, 7, 11, 251, 13, 11, 53, 13, 17, 41, 7, 7, 41, 37, 11, 11, 13, 13, 41, 7, 7, 17, 61, 11, 11, 13, 13, 53, 37, 17, 17, 7, 41, 197, 7, 11, 227, 13, 7, 197, 13, 7, 11, 7, 7, 11, 7, 11, 11, 13, 7, 17, 13, 7, 11, 61, 13, 11, 7, 7, 17, 37, 11, 11, 7, 13, 53, 181, 11, 17, 13, 7, 41, 37]
private lemma ok7 : checkChunk 909 ch7 = true := by decide
private lemma len7 : ch7.length = 128 := by decide
private def ch8 : List ℕ := [17, 11, 7, 13, 41, 7, 11, 17, 13, 11, 41, 7, 7, 41, 7, 7, 11, 13, 11, 11, 7, 13, 17, 61, 11, 17, 7, 7, 233, 457, 11, 11, 13, 13, 197, 7, 7, 17, 61, 7, 11, 7, 7, 11, 37, 11, 11, 7, 13, 17, 37, 7, 17, 13, 41, 11, 37, 13, 53, 61, 7, 17, 97, 233, 11, 37, 13, 227, 61, 37, 17, 37, 7, 41, 7, 41, 11, 7, 11, 227, 13, 7, 17, 13, 17, 11, 397, 13, 53, 7, 7, 17, 7, 11, 11, 13, 7, 53, 13, 17, 11, 61, 13, 251, 7, 7, 17, 7, 11, 11, 13, 7, 233, 13, 7, 11, 97, 7, 11, 7, 13, 11, 37, 11, 17, 7, 7, 17]
private lemma ok8 : checkChunk 1037 ch8 = true := by decide
private lemma len8 : ch8.length = 128 := by decide
private def ch9 : List ℕ := [61, 11, 11, 13, 13, 233, 37, 17, 17, 7, 41, 41, 7, 7, 53, 13, 7, 11, 7, 13, 11, 7, 11, 17, 13, 11, 17, 13, 7, 53, 61, 7, 11, 7, 7, 11, 97, 7, 11, 7, 13, 11, 7, 11, 17, 13, 11, 17, 7, 17, 41, 7, 11, 251, 7, 11, 227, 13, 11, 53, 13, 7, 41, 7, 17, 11, 7, 11, 41, 13, 11, 17, 7, 17, 53, 61, 7, 53, 13, 7, 11, 7, 13, 11, 37, 11, 17, 13, 41, 17, 151, 17, 251, 37, 7, 41, 37, 41, 11, 97, 13, 197, 37, 7, 17, 61, 37, 11, 7, 13, 41, 37, 7, 17, 7, 41, 11, 7, 7, 227, 13, 7, 11, 13, 13, 11, 61, 13]
private lemma ok9 : checkChunk 1165 ch9 = true := by decide
private lemma len9 : ch9.length = 128 := by decide
private def ch10 : List ℕ := [17, 97, 61, 17, 7, 37, 197, 61, 11, 41, 7, 7, 53, 97, 11, 11, 13, 13, 41, 7, 17, 17, 181, 7, 41, 7, 53, 11, 97, 11, 53, 7, 53, 17, 37, 11, 53, 13, 7, 53, 37, 17, 11, 7, 7, 41, 7, 11, 11, 13, 7, 197, 13, 7, 11, 37, 7, 11, 7, 7, 11, 7, 11, 11, 7, 11, 17, 13, 7, 17, 7, 7, 11, 37, 7, 11, 13, 13, 11, 7, 7, 17, 151, 11, 11, 7, 13, 41, 37, 7, 17, 7, 41, 11, 37, 11, 53, 13, 7, 17, 37, 17, 11, 7, 13, 41, 277, 11, 17, 7, 7, 233, 61, 7, 11, 7, 7, 11, 61, 11, 11, 13, 13, 17, 7, 17, 17, 181]
private lemma ok10 : checkChunk 1293 ch10 = true := by decide
private lemma len10 : ch10.length = 128 := by decide
private def ch11 : List ℕ := [11, 227, 13, 7, 41, 7, 17, 11, 7, 11, 197, 13, 7, 17, 13, 7, 11, 7, 13, 11, 97, 11, 17, 13, 61, 17, 7, 17, 53, 61, 7, 53, 13, 37, 11, 7, 13, 41, 7, 11, 17, 7, 11, 227, 13, 7, 41, 13, 17, 11, 7, 13, 197, 97, 11, 17, 7, 61, 53, 61, 11, 53, 13, 7, 41, 7, 17, 11, 7, 11, 557, 7, 7, 17, 13, 11, 11, 13, 13, 41, 37, 17, 17, 397, 41, 197, 7, 7, 233, 61, 11, 11, 7, 13, 743, 37, 7, 17, 7, 41, 11, 37, 11, 227, 13, 7, 17, 7, 17, 11, 61, 7, 197, 13, 53, 11, 37, 7, 53, 61, 7, 11, 37, 13, 11, 61, 7, 17]
private lemma ok11 : checkChunk 1421 ch11 = true := by decide
private lemma len11 : ch11.length = 128 := by decide
private def ch12 : List ℕ := [7, 151, 11, 7, 11, 53, 13, 11, 17, 13, 17, 41, 61, 7, 53, 397, 53, 11, 7, 7, 227, 151, 11, 11, 13, 13, 41, 7, 17, 17, 37, 11, 41, 13, 41, 53, 541, 17, 53, 277, 7, 233, 7, 7, 11, 277, 11, 11, 13, 7, 17, 151, 7, 11, 7, 13, 11, 37, 11, 17, 7, 41, 17, 7, 11, 53, 13, 7, 233, 7, 17, 11, 37, 7, 41, 13, 41, 11, 277, 13, 227, 61, 37, 17, 7, 7, 41, 7, 7, 11, 13, 11, 11, 13, 7, 17, 61, 17, 11, 37, 13, 41, 151, 37, 17, 277, 53, 41, 7, 7, 233, 181, 7, 11, 13, 7, 11, 37, 7, 11, 7, 13, 11, 7, 7, 17, 13, 11]
private lemma ok12 : checkChunk 1549 ch12 = true := by decide
private lemma len12 : ch12.length = 128 := by decide
private def ch13 : List ℕ := [11, 13, 7, 53, 7, 17, 11, 487, 11, 227, 7, 7, 17, 61, 11, 11, 7, 7, 41, 151, 11, 11, 13, 13, 41, 7, 7, 17, 433, 11, 11, 13, 13, 53, 7, 17, 17, 7, 11, 197, 13, 11, 53, 13, 17, 41, 37, 7, 53, 61, 41, 11, 277, 13, 197, 7, 37, 17, 61, 7, 41, 7, 7, 11, 7, 7, 11, 13, 11, 11, 13, 13, 17, 181, 17, 17, 7, 37, 269, 61, 7, 41, 13, 53, 11, 37, 7, 233, 61, 7, 11, 37, 13, 11, 7, 7, 17, 7, 11, 11, 7, 7, 197, 13, 7, 11, 13, 13, 11, 7, 7, 17, 277, 11, 11, 13, 7, 233, 61, 17, 11, 7, 7, 41, 37, 11, 11, 7]
private lemma ok13 : checkChunk 1677 ch13 = true := by decide
private lemma len13 : ch13.length = 128 := by decide
private def ch14 : List ℕ := [13, 41, 37, 11, 17, 13, 7, 41, 151, 7, 11, 7, 13, 11, 7, 11, 17, 13, 7, 17, 13, 7, 11, 37, 7, 11, 61, 13, 11, 37, 13, 17, 7, 41, 17, 61, 11, 227, 7, 7, 41, 7, 11, 11, 13, 11, 197, 13, 7, 17, 151, 7, 11, 7, 13, 11, 97, 7, 17, 13, 53, 11, 7, 13, 53, 61, 7, 17, 13, 7, 11, 37, 7, 11, 277, 13, 11, 151, 13, 17, 151, 37, 17, 7, 53, 41, 7, 7, 197, 13, 11, 11, 7, 13, 53, 61, 11, 17, 13, 7, 41, 7, 17, 11, 7, 11, 41, 13, 11, 17, 13, 17, 53, 7, 7, 53, 37, 11, 11, 7, 13, 41, 37, 11, 17, 13, 7, 197]
private lemma ok14 : checkChunk 1805 ch14 = true := by decide
private lemma len14 : ch14.length = 128 := by decide
private def ch15 : List ℕ := [7, 7, 11, 37, 11, 11, 7, 13, 17, 61, 11, 17, 13, 7, 197, 7, 17, 11, 61, 7, 41, 13, 53, 11, 97, 13, 227, 61, 7, 17, 7, 37, 11, 7, 7, 41, 7, 11, 11, 7, 7, 557, 13, 11, 11, 13, 7, 41, 7, 17, 11, 277, 11, 41, 13, 61, 17, 151, 7, 53, 37, 53, 11, 37, 13, 53, 37, 41, 17, 7, 37, 197, 541, 11, 41, 7, 7, 251, 7, 11, 11, 7, 11, 197, 7, 7, 17, 13, 7, 11, 13, 13, 11, 61, 13, 17, 97, 181, 17, 7, 7, 197, 61, 7, 11, 13, 13, 11, 37, 13, 17, 7, 41, 17, 7, 11, 227, 13, 11, 41, 7, 7, 41, 61, 7, 11, 13, 13]
private lemma ok15 : checkChunk 1933 ch15 = true := by decide
private lemma len15 : ch15.length = 128 := by decide
private def ch16 : List ℕ := [11, 37, 7, 17, 61, 37, 11, 61, 13, 41, 7, 7, 17, 7, 11, 11, 7, 11, 53, 13, 11, 17, 13, 7, 269, 7, 7, 11, 277, 11, 11, 13, 13, 17, 433, 7, 17, 61, 53, 11, 37, 13, 53, 37, 41, 17, 37, 7, 53, 151, 41, 11, 7, 13, 251, 7, 7, 17, 13, 11, 11, 7, 7, 197, 61, 11, 11, 7, 7, 41, 61, 11, 11, 7, 13, 197, 7, 7, 17, 13, 11, 11, 7, 7, 233, 37, 11, 11, 7, 13, 41, 7, 11, 17, 13, 7, 41, 13, 17, 11, 97, 13, 41, 37, 151, 17, 37, 37, 53, 61, 7, 41, 37, 37, 11, 7, 7, 41, 37, 11, 11, 7, 13, 53, 181, 7, 17, 13]
private lemma ok16 : checkChunk 2061 ch16 = true := by decide
private lemma len16 : ch16.length = 128 := by decide
private def ch17 : List ℕ := [7, 11, 61, 13, 11, 7, 13, 17, 61, 11, 17, 13, 37, 53, 7, 17, 41, 7, 11, 197, 13, 11, 41, 7, 17, 269, 151, 11, 53, 7, 7, 41, 151, 11, 11, 13, 13, 197, 97, 7, 17, 61, 7, 11, 7, 13, 11, 7, 11, 17, 7, 11, 17, 13, 11, 197, 13, 17, 197, 7, 7, 593, 181, 11, 11, 7, 13, 227, 61, 11, 17, 13, 7, 41, 37, 7, 11, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 17, 17, 37, 17, 233, 7, 7, 41, 37, 11, 11, 13, 7, 233, 61, 7, 11, 61, 13, 11, 37, 13, 17, 7, 41, 17, 61, 7, 227, 13, 7, 11, 61, 7, 11, 37, 13, 11, 277, 13, 17]
private lemma ok17 : checkChunk 2189 ch17 = true := by decide
private lemma len17 : ch17.length = 128 := by decide
private def ch18 : List ℕ := [181, 7, 17, 61, 37, 11, 61, 13, 41, 7, 7, 17, 7, 11, 11, 7, 7, 53, 13, 7, 11, 13, 7, 11, 277, 13, 11, 7, 13, 17, 7, 11, 17, 13, 11, 41, 7, 17, 53, 37, 11, 227, 7, 41, 41, 37, 11, 53, 13, 37, 41, 7, 7, 41, 97, 7, 11, 7, 13, 11, 37, 11, 17, 13, 41, 17, 7, 17, 53, 61, 7, 251, 13, 53, 11, 151, 13, 557, 433, 97, 17, 37, 7, 251, 7, 7, 11, 7, 11, 11, 7, 7, 17, 13, 11, 11, 13, 7, 53, 7, 17, 11, 97, 11, 41, 13, 7, 17, 151, 17, 11, 61, 13, 251, 37, 37, 17, 37, 41, 41, 37, 7, 197, 181, 41, 11, 7, 13]
private lemma ok18 : checkChunk 2317 ch18 = true := by decide
private lemma len18 : ch18.length = 128 := by decide
private def ch19 : List ℕ := [53, 7, 11, 17, 13, 11, 197, 7, 17, 53, 61, 11, 41, 13, 7, 53, 61, 7, 11, 97, 13, 11, 7, 13, 17, 61, 11, 17, 7, 7, 233, 7, 11, 11, 7, 11, 197, 13, 7, 17, 13, 7, 11, 151, 13, 11, 7, 7, 17, 7, 11, 11, 13, 11, 197, 13, 7, 17, 37, 7, 11, 37, 7, 11, 7, 13, 11, 7, 7, 17, 13, 11, 11, 7, 7, 41, 37, 11, 11, 13, 13, 41, 7, 17, 17, 61, 11, 53, 7, 37, 41, 97, 7, 41, 13, 53, 11, 37, 13, 233, 61, 7, 17, 7, 37, 11, 7, 11, 41, 13, 11, 17, 7, 7, 53, 151, 7, 11, 13, 7, 11, 61, 7, 11, 97, 13, 11, 61]
private lemma ok19 : checkChunk 2445 ch19 = true := by decide
private lemma len19 : ch19.length = 128 := by decide
private def ch20 : List ℕ := [13, 17, 181, 37, 17, 37, 53, 41, 7, 41, 53, 7, 11, 557, 13, 11, 197, 13, 7, 41, 7, 17, 11, 151, 7, 41, 13, 61, 11, 7, 13, 53, 61, 7, 17, 13, 97, 11, 37, 7, 53, 37, 41, 11, 97, 13, 227, 151, 7, 17, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 17, 17, 61, 17, 53, 7, 53, 41, 97, 11, 53, 7, 61, 41, 7, 7, 197, 13, 11, 11, 13, 13, 41, 7, 17, 17, 7, 11, 269, 7, 11, 197, 13, 11, 53, 13, 7, 53, 97, 17, 11, 7, 13, 197, 37, 11, 17, 13, 7, 41, 7, 17, 11, 37, 11, 233, 13, 41, 17, 37, 17, 53, 151, 41, 197, 7, 37, 233]
private lemma ok20 : checkChunk 2573 ch20 = true := by decide
private lemma len20 : ch20.length = 128 := by decide
private def ch21 : List ℕ := [7, 11, 41, 7, 11, 227, 7, 11, 197, 13, 7, 227, 13, 7, 11, 7, 7, 11, 397, 11, 11, 13, 7, 17, 151, 7, 11, 7, 7, 11, 37, 7, 11, 13, 13, 11, 37, 13, 17, 541, 37, 17, 7, 37, 41, 7, 7, 41, 7, 11, 11, 13, 11, 197, 13, 17, 17, 7, 7, 41, 7, 11, 11, 13, 11, 41, 7, 7, 17, 61, 7, 11, 7, 13, 11, 37, 11, 17, 13, 41, 17, 61, 17, 227, 433, 7, 197, 37, 7, 11, 37, 7, 11, 7, 13, 11, 37, 7, 17, 13, 37, 11, 7, 13, 41, 97, 11, 17, 13, 233, 197, 61, 17, 53, 61, 37, 53, 97, 7, 41, 61, 37, 11, 37, 13, 41, 7, 7]
private lemma ok21 : checkChunk 2701 ch21 = true := by decide
private lemma len21 : ch21.length = 128 := by decide
private def ch22 : List ℕ := [17, 181, 7, 11, 7, 7, 11, 7, 7, 11, 13, 11, 11, 7, 13, 17, 151, 11, 17, 13, 7, 233, 97, 7, 11, 7, 13, 11, 37, 7, 17, 13, 37, 11, 7, 13, 41, 7, 11, 17, 13, 11, 41, 13, 17, 53, 181, 7, 53, 7, 7, 11, 61, 7, 11, 13, 13, 11, 61, 13, 17, 61, 61, 17, 37, 197, 53, 37, 7, 53, 7, 41, 11, 151, 7, 53, 13, 37, 11, 7, 13, 41, 7, 11, 17, 7, 11, 41, 13, 7, 197, 13, 7, 11, 97, 13, 11, 97, 7, 17, 7, 61, 11, 7, 7, 227, 13, 7, 11, 7, 13, 11, 7, 7, 17, 13, 11, 11, 7, 7, 53, 541, 11, 11, 13, 13, 41, 7]
private lemma ok22 : checkChunk 2829 ch22 = true := by decide
private lemma len22 : ch22.length = 128 := by decide
private def ch23 : List ℕ := [17, 17, 7, 11, 41, 13, 11, 53, 13, 17, 41, 37, 7, 41, 7, 37, 11, 277, 11, 41, 7, 37, 17, 151, 11, 41, 13, 7, 233, 37, 17, 11, 37, 13, 227, 61, 41, 17, 61, 61, 233, 7, 37, 593]
private lemma ok23 : checkChunk 2957 ch23 = true := by decide
private lemma len23 : ch23.length = 44 := by decide

lemma solve_all {n : ℕ} (h12 : 12 < n) (h3000 : n ≤ 3000) : 0 < OMA.S_oeis_a237168.a n := by
  have hq : (n - 13) / 128 < 24 := by omega
  generalize hk : (n - 13) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 13 ch0 ok0 (n - 13) (by rw [len0]; omega) (by omega)
  · exact solve_chunk 141 ch1 ok1 (n - 141) (by rw [len1]; omega) (by omega)
  · exact solve_chunk 269 ch2 ok2 (n - 269) (by rw [len2]; omega) (by omega)
  · exact solve_chunk 397 ch3 ok3 (n - 397) (by rw [len3]; omega) (by omega)
  · exact solve_chunk 525 ch4 ok4 (n - 525) (by rw [len4]; omega) (by omega)
  · exact solve_chunk 653 ch5 ok5 (n - 653) (by rw [len5]; omega) (by omega)
  · exact solve_chunk 781 ch6 ok6 (n - 781) (by rw [len6]; omega) (by omega)
  · exact solve_chunk 909 ch7 ok7 (n - 909) (by rw [len7]; omega) (by omega)
  · exact solve_chunk 1037 ch8 ok8 (n - 1037) (by rw [len8]; omega) (by omega)
  · exact solve_chunk 1165 ch9 ok9 (n - 1165) (by rw [len9]; omega) (by omega)
  · exact solve_chunk 1293 ch10 ok10 (n - 1293) (by rw [len10]; omega) (by omega)
  · exact solve_chunk 1421 ch11 ok11 (n - 1421) (by rw [len11]; omega) (by omega)
  · exact solve_chunk 1549 ch12 ok12 (n - 1549) (by rw [len12]; omega) (by omega)
  · exact solve_chunk 1677 ch13 ok13 (n - 1677) (by rw [len13]; omega) (by omega)
  · exact solve_chunk 1805 ch14 ok14 (n - 1805) (by rw [len14]; omega) (by omega)
  · exact solve_chunk 1933 ch15 ok15 (n - 1933) (by rw [len15]; omega) (by omega)
  · exact solve_chunk 2061 ch16 ok16 (n - 2061) (by rw [len16]; omega) (by omega)
  · exact solve_chunk 2189 ch17 ok17 (n - 2189) (by rw [len17]; omega) (by omega)
  · exact solve_chunk 2317 ch18 ok18 (n - 2317) (by rw [len18]; omega) (by omega)
  · exact solve_chunk 2445 ch19 ok19 (n - 2445) (by rw [len19]; omega) (by omega)
  · exact solve_chunk 2573 ch20 ok20 (n - 2573) (by rw [len20]; omega) (by omega)
  · exact solve_chunk 2701 ch21 ok21 (n - 2701) (by rw [len21]; omega) (by omega)
  · exact solve_chunk 2829 ch22 ok22 (n - 2829) (by rw [len22]; omega) (by omega)
  · exact solve_chunk 2957 ch23 ok23 (n - 2957) (by rw [len23]; omega) (by omega)

end OeisA237168R1H1

theorem OMA.solution : OMA.R_oeis_a237168_R1.H1 := fun _ h12 h3000 =>
  OeisA237168R1H1.solve_all h12 h3000
