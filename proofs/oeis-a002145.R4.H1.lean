import OMAReductions.R_oeis_a002145_R4

namespace OeisA002145R4H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def isPrime2400 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma mem_smallPrimes_of_prime_le {p : ℕ} (hp : p.Prime) (hle : p ≤ 48) :
    p ∈ smallPrimes := by
  have h : ∀ q ∈ Finset.range 49, q.Prime → q ∈ smallPrimes := by decide
  exact h p (Finset.mem_range.mpr (by omega)) hp

lemma prime_of_isPrime2400 {n : ℕ} (hn : n ≤ 2400) (h : isPrime2400 n = true) :
    n.Prime := by
  simp only [isPrime2400, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ 48 := by nlinarith
  have hmem : n.minFac ∈ smallPrimes := mem_smallPrimes_of_prime_le hp hle
  rcases hall n.minFac hmem with hnot | hmod
  · exact hnot hsq
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

def witnesses : List ℕ := [
  5, 17, 13, 5, 29, 13, 17, 5, 37, 5, 5, 13, 5, 5, 13, 13, 17, 37, 29, 5,
  37, 13, 5, 61, 5, 17, 13, 17, 5, 73, 5, 17, 13, 5, 5, 13, 13, 17, 37, 29,
  29, 37, 5, 5, 13, 5, 17, 13, 17, 5, 37, 13, 5, 37, 5, 5, 13, 13, 5, 61,
  13, 17, 37, 5, 5, 13, 13, 17, 61, 5, 29, 13, 5, 5, 13, 13, 17, 37, 5, 29,
  13, 17, 5, 61, 5, 5, 13, 5, 17, 13, 5, 29, 13, 5, 41, 13, 17, 5, 37, 5,
  5, 13, 13, 17, 61, 29, 29, 37, 37, 41, 73, 53, 5, 61, 13, 5, 73, 13, 17, 109,
  5, 29, 13, 17, 5, 109, 13, 5, 37, 5, 17, 13, 17, 5, 61, 5, 17, 13, 5, 5,
  13, 13, 17, 37, 29, 5, 37, 13, 5, 61, 5, 17, 13, 5, 5, 13, 13, 17, 37, 29,
  5, 37, 5, 17, 13, 17, 29, 61, 5, 41, 13, 17, 53, 97, 5, 5, 13, 5, 5, 13,
  13, 17, 37, 29, 5, 37, 13, 5, 61, 13, 5, 61, 5, 17, 13, 17, 29, 97, 5, 5,
  13, 13, 17, 109, 5, 5, 13, 13, 17, 73, 29, 29, 37, 37, 41, 73, 53, 5, 61, 5,
  5, 13, 13, 5, 109, 13, 17, 37, 37, 5, 109, 13, 17, 61, 5, 29, 13, 5, 5, 13,
  5, 17, 13, 5, 29, 13, 17, 5, 37, 13, 5, 37, 5, 17, 13, 17, 29, 61, 5, 5,
  13, 13, 5, 97, 5, 17, 13, 5, 29, 13, 17, 41, 37, 5, 53, 13, 17, 113, 61, 29,
  5, 37, 13, 5, 73, 5, 17, 13, 5, 5, 13, 13, 5, 37, 5, 17, 13, 5, 29, 13,
  17, 41, 37, 29, 5, 37, 13, 5, 61, 5, 5, 13, 13, 17, 73, 5, 29, 13, 17, 41,
  97, 29, 53, 37, 41, 5, 73, 13, 5, 61, 5, 17, 13, 17, 29, 109, 29, 5, 37, 13,
  17, 109, 5, 5, 13, 13, 17, 73, 5, 29, 13, 17, 41, 97, 29, 5, 37, 5, 5, 13,
  13, 17, 61, 29, 29, 37, 37, 41, 109, 53, 53, 61, 5, 5, 13, 13, 17, 193, 29, 29,
  37, 37, 41, 109, 5, 5, 13, 5, 5, 13, 5, 17, 13, 17, 5, 37, 13, 17, 37, 5,
  29, 13, 5, 41, 13, 17, 53, 37, 5, 5, 13, 13, 5, 61, 13, 5, 37, 13, 5, 73,
  5, 17, 13, 5, 29, 13, 17, 41, 37, 5, 53, 13, 5, 89, 13, 5, 89, 13, 17, 89,
  37, 29, 101, 37, 41, 113, 61, 53, 137, 61, 5, 137, 13, 5, 5, 13, 13, 5, 37, 13,
  5, 37, 13, 5, 61, 13, 17, 61, 5, 29, 13, 17, 5, 97, 13, 17, 37, 41, 5, 109,
  13, 17, 61, 5, 5, 13, 13, 17, 157, 5, 29, 13, 5, 41, 13, 17, 53, 37, 5, 89,
  13, 17, 5, 61, 13, 5, 37, 5, 17, 13, 17, 29, 61, 5, 41, 13, 17, 5, 109, 5,
  5, 13, 13, 5, 73, 5, 17, 13, 17, 29, 73, 29, 41, 37, 41, 53, 73, 53, 5, 61,
  5, 17, 13, 17, 5, 109, 13, 17, 37, 41, 29, 109, 5, 5, 13, 5, 17, 13, 5, 5,
  13, 13, 5, 37, 13, 17, 37, 37, 5, 61, 5, 17, 13, 17, 5, 73, 13, 17, 37, 5,
  5, 13, 5, 5
]

def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | e, r :: rest =>
      (decide (r ≤ e) && decide (r % 4 = 1) && decide ((e - r) % 4 = 1) &&
        isPrime2400 r && isPrime2400 (e - r)) &&
      checkFrom (e + 4) rest

set_option maxRecDepth 4000 in
lemma checkFrom_ok : checkFrom 66 witnesses = true := by decide

set_option maxRecDepth 4000 in
lemma witnesses_length : witnesses.length = 584 := by decide

lemma checkFrom_get {e : ℕ} :
    ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length),
      checkFrom e L = true →
      let r := L[k]
      let ek := e + 4 * k
      r ≤ ek ∧ r % 4 = 1 ∧ (ek - r) % 4 = 1 ∧
        isPrime2400 r = true ∧ isPrime2400 (ek - r) = true
  | [], _, hk, _ => (Nat.not_lt_zero _ hk).elim
  | r :: rest, 0, _, h => by
      simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩
  | _ :: rest, k + 1, hk, h => by
      simp only [checkFrom, Bool.and_eq_true] at h
      have ih := checkFrom_get rest k (by simpa using hk) h.2
      have heq : e + 4 + 4 * k = e + 4 * (k + 1) := by omega
      simpa [heq] using ih

end OeisA002145R4H1

theorem OMA.solution : OMA.R_oeis_a002145_R4.H1 := by
  intro e h66 h2400 hmod
  let k := (e - 66) / 4
  have hk : k < OeisA002145R4H1.witnesses.length := by
    rw [OeisA002145R4H1.witnesses_length]; omega
  have he : 66 + 4 * k = e := by omega
  have hchk := OeisA002145R4H1.checkFrom_get OeisA002145R4H1.witnesses k hk
    OeisA002145R4H1.checkFrom_ok
  rw [he] at hchk
  obtain ⟨hle, hr4, hs4, hrp, hsp⟩ := hchk
  let r := OeisA002145R4H1.witnesses[k]
  refine ⟨r, Finset.mem_range.mpr (by omega), e - r, Finset.mem_range.mpr (by omega),
    OeisA002145R4H1.prime_of_isPrime2400 (by omega) hrp,
    OeisA002145R4H1.prime_of_isPrime2400 (by omega) hsp,
    hr4, hs4, by omega⟩
