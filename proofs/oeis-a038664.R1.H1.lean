import OMAReductions.R_oeis_a038664_R1

namespace OeisA038664R1H1

def checkComp : ℕ → List ℕ → Bool
  | _, [] => true
  | q, d :: rest => (decide (2 ≤ d) && decide (d < q) && decide (q % d = 0)) && checkComp (q + 1) rest

lemma not_prime_of_checkComp :
    ∀ (L : List ℕ) (a q : ℕ), checkComp a L = true → a ≤ q → q < a + L.length → ¬ q.Prime
  | [], _, _, _, hle, hlt => by simp at hlt; omega
  | d :: rest, a, q, hchk, hle, hlt => by
      simp only [checkComp, Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases hq : q = a
      · subst hq
        intro hp
        have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hchk.1.2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
      · exact not_prime_of_checkComp rest (a + 1) q hchk.2 (by omega) (by simp at hlt; omega)

lemma gap_witness (p n : ℕ) (L : List ℕ)
    (hp : p.Prime) (hp2 : (p + 2 * n).Prime)
    (hlen : L.length = 2 * n - 1)
    (hchk : checkComp (p + 1) L = true) :
    ∃ p' : ℕ, p'.Prime ∧ (p' + 2 * n).Prime ∧ ∀ q : ℕ, p' < q → q < p' + 2 * n → ¬ q.Prime := by
  refine ⟨p, hp, hp2, fun q h1 h2 => ?_⟩
  exact not_prime_of_checkComp L (p + 1) q hchk (by omega) (by omega)

end OeisA038664R1H1

open OeisA038664R1H1 in
theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := by
  intro n h1 h40
  interval_cases n
  · exact gap_witness 3 1 [2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 7 2 [2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 23 3 [2, 5, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 89 4 [2, 7, 2, 3, 2, 5, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 139 5 [2, 3, 2, 11, 2, 5, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 199 6 [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 113 7 [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 1831 8 [2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 523 9 [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 887 10 [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 1129 11 [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 1669 12 [2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 2477 13 [2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 2971 14 [2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 4297 15 [2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 5591 16 [2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 1327 17 [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 9551 18 [2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 30593 19 [2, 5, 2, 3, 2, 37, 2, 71, 2, 3, 2, 5, 2, 127, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 67, 2, 3, 2, 113, 2, 5, 2, 3, 2, 109, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 19333 20 [2, 3, 2, 61, 2, 83, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 37, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 17, 2, 3, 2, 107, 2, 7, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 16141 21 [2, 3, 2, 5, 2, 67, 2, 3, 2, 31, 2, 29, 2, 3, 2, 107, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 15683 22 [2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 41, 2, 3, 2, 113, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3, 2, 5, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 81463 23 [2, 3, 2, 41, 2, 257, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 227, 2, 3, 2, 13, 2, 11, 2, 3, 2, 149, 2, 5, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 28229 24 [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 31, 2, 61, 2, 3, 2, 47, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 23, 2, 3, 2, 17, 2, 7, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 31907 25 [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 137, 2, 3, 2, 5, 2, 7, 2, 3, 2, 37, 2, 11, 2, 3, 2, 109, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 43, 2, 89, 2, 3, 2, 5, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 19609 26 [2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 67, 2, 29, 2, 3, 2, 73, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 11, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 35617 27 [2, 3, 2, 179, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 157, 2, 29, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 101, 2, 3, 2, 181, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 53, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 82073 28 [2, 5, 2, 3, 2, 211, 2, 79, 2, 3, 2, 5, 2, 23, 2, 3, 2, 103, 2, 11, 2, 3, 2, 53, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 157, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 41, 2, 3, 2, 17, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 44293 29 [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 127, 2, 3, 2, 19, 2, 97, 2, 3, 2, 43, 2, 5, 2, 3, 2, 101, 2, 11, 2, 3, 2, 5, 2, 61, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 43331 30 [2, 17, 2, 3, 2, 7, 2, 19, 2, 3, 2, 89, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2, 191, 2, 3, 2, 131, 2, 103, 2, 3, 2, 17, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 43, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 34061 31 [2, 23, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 53, 2, 173, 2, 3, 2, 5, 2, 89, 2, 3, 2, 73, 2, 103, 2, 3, 2, 7, 2, 13, 2, 3, 2, 67, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 109, 2, 3, 2, 149, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 89689 32 [2, 3, 2, 257, 2, 5, 2, 3, 2, 19, 2, 271, 2, 3, 2, 5, 2, 109, 2, 3, 2, 283, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 53, 2, 61, 2, 3, 2, 5, 2, 19, 2, 3, 2, 43, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 162143 33 [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 167, 2, 3, 2, 31, 2, 17, 2, 3, 2, 257, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 127, 2, 157, 2, 3, 2, 5, 2, 79, 2, 3, 2, 59, 2, 241, 2, 3, 2, 7, 2, 61, 2, 3, 2, 19, 2, 5, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 134513 34 [2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2, 29, 2, 7, 2, 3, 2, 13, 2, 19, 2, 3, 2, 83, 2, 5, 2, 3, 2, 157, 2, 197, 2, 3, 2, 5, 2, 239, 2, 3, 2, 7, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2, 23, 2, 5, 2, 3, 2, 59, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 173359 35 [2, 3, 2, 53, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 281, 2, 3, 2, 13, 2, 7, 2, 3, 2, 83, 2, 41, 2, 3, 2, 11, 2, 5, 2, 3, 2, 317, 2, 59, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 19, 2, 3, 2, 17, 2, 37, 2, 3, 2, 61, 2, 5, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 31397 36 [2, 17, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 89, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 53, 2, 3, 2, 17, 2, 5, 2, 3, 2, 149, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 71, 2, 3, 2, 83, 2, 163, 2, 3, 2, 73, 2, 5, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 404597 37 [2, 13, 2, 3, 2, 271, 2, 5, 2, 3, 2, 401, 2, 311, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 47, 2, 3, 2, 239, 2, 41, 2, 3, 2, 293, 2, 5, 2, 3, 2, 23, 2, 167, 2, 3, 2, 5, 2, 173, 2, 3, 2, 13, 2, 113, 2, 3, 2, 11, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 212701 38 [2, 3, 2, 5, 2, 11, 2, 3, 2, 347, 2, 37, 2, 3, 2, 281, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 199, 2, 3, 2, 5, 2, 7, 2, 3, 2, 229, 2, 19, 2, 3, 2, 79, 2, 41, 2, 3, 2, 31, 2, 5, 2, 3, 2, 151, 2, 137, 2, 3, 2, 5, 2, 263, 2, 3, 2, 13, 2, 11, 2, 3, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 188029 39 [2, 3, 2, 59, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 173, 2, 383, 2, 3, 2, 89, 2, 181, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 19, 2, 7, 2, 3, 2, 127, 2, 11, 2, 3, 2, 239, 2, 5, 2, 3, 2, 79, 2, 137, 2, 3, 2, 5, 2] (by norm_num) (by norm_num) (by decide) (by decide)
  · exact gap_witness 542603 40 [2, 5, 2, 3, 2, 73, 2, 281, 2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 17, 2, 3, 2, 163, 2, 431, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 79, 2, 71, 2, 3, 2, 17, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 421, 2, 127, 2, 3, 2, 5, 2, 29, 2, 3, 2, 661, 2] (by norm_num) (by norm_num) (by decide) (by decide)
