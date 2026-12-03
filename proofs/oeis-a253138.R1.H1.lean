import OMAReductions.R_oeis_a253138_R1

namespace OeisA253138R1H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

private def checkDivs (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => if n < p * p then true else if n % p == 0 then false else checkDivs n rest

private def isPrime27500 (n : ℕ) : Bool :=
  2 ≤ n && checkDivs n smallPrimes

private lemma checkDivs_sound : ∀ (L : List ℕ) (n : ℕ),
    L.Pairwise (· ≤ ·) → checkDivs n L = true → ∀ p ∈ L, p * p ≤ n → n % p ≠ 0
  | [], _, _, _, _, hp, _ => nomatch hp
  | q :: rest, n, hsort, hchk, p, hp, hsq => by
      simp only [checkDivs] at hchk
      split_ifs at hchk with hlt hmod
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · omega
        · have hqp : q ≤ p := (List.pairwise_cons.mp hsort).1 p hmem
          have : q * q ≤ p * p := Nat.mul_le_mul hqp hqp
          omega
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · simpa using hmod
        · exact checkDivs_sound rest n (List.pairwise_cons.mp hsort).2 hchk p hmem hsq

private lemma smallPrimes_sorted : smallPrimes.Pairwise (· ≤ ·) := by decide

set_option maxRecDepth 2000 in
private lemma isPrime27500_sound {n : ℕ} (hn : n ≤ 27500) (h : isPrime27500 n = true) :
    n.Prime := by
  simp only [isPrime27500, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ 165 := by nlinarith
  have hmem : n.minFac ∈ smallPrimes := by
    have hall : ∀ q ∈ Finset.range 166, q.Prime → q ∈ smallPrimes := by decide
    exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
  exact checkDivs_sound smallPrimes n smallPrimes_sorted h.2 n.minFac hmem hsq
    (Nat.mod_eq_zero_of_dvd hdvd)

private lemma checkDivs_complete : ∀ (L : List ℕ) (n : ℕ),
    n.Prime → (∀ p ∈ L, 2 ≤ p) → checkDivs n L = true
  | [], _, _, _ => rfl
  | q :: rest, n, hn, h2 => by
      simp only [checkDivs]
      split_ifs with hlt hmod
      · rfl
      · exfalso
        have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        have hq2 : 2 ≤ q := h2 q (List.mem_cons_self ..)
        rcases hn.eq_one_or_self_of_dvd q hdvd with h1 | rfl
        · omega
        · nlinarith
      · exact checkDivs_complete rest n hn (fun p hp => h2 p (List.mem_cons_of_mem _ hp))

private lemma isPrime27500_complete {n : ℕ} (hn : n.Prime) : isPrime27500 n = true := by
  simp only [isPrime27500, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hn.two_le, checkDivs_complete smallPrimes n hn ?_⟩
  have h : ∀ p ∈ smallPrimes, 2 ≤ p := by decide
  exact h

private def semiList : List (ℕ × ℕ) := [(3, 3), (3, 5), (3, 7), (5, 5), (3, 11), (5, 7), (3, 13), (7, 7), (3, 17), (5, 11), (3, 19), (5, 13), (3, 23), (7, 11), (5, 17), (3, 29), (7, 13), (3, 31), (5, 29)]
private def cList : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma semiList_prime : ∀ ab ∈ semiList, ab.1.Prime ∧ ab.2.Prime := by decide
private lemma cList_prime : ∀ c ∈ cList, c.Prime := by decide

private lemma semiprime_of_mul {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    OMA.S_oeis_a253138.IsSemiprime (a * b) := by
  rw [OMA.S_oeis_a253138.IsSemiprime, ArithmeticFunction.cardFactors_mul ha.ne_zero hb.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime ha, ArithmeticFunction.cardFactors_apply_prime hb]

private def hasPair (m : ℕ) : Bool :=
  isPrime27500 (m - 2) ||
  semiList.any fun ab =>
    let s := ab.1 * ab.2
    decide (s < m) &&
    let t := 2 * m - s
    cList.any fun c => decide (t % c = 0) && isPrime27500 (t / c)

private lemma hasPair_sound {m : ℕ} (h13 : 13 ≤ m) (hm : m ≤ 27449) (h : hasPair m = true) :
    ∃ s t : ℕ, s < t ∧ OMA.S_oeis_a253138.IsSemiprime s ∧
      OMA.S_oeis_a253138.IsSemiprime t ∧ s + t = 2 * m := by
  simp only [hasPair, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with htwin | ⟨⟨a, b⟩, hab, hlt, c, hc, hmod, hpd⟩
  · have hp2 : (m - 2).Prime := isPrime27500_sound (by omega) htwin
    refine ⟨2 * 2, 2 * (m - 2), by omega,
      semiprime_of_mul Nat.prime_two Nat.prime_two,
      semiprime_of_mul Nat.prime_two hp2, by omega⟩
  · have ⟨ha, hb⟩ := semiList_prime (a, b) hab
    have hc' := cList_prime c hc
    have hd_le : (2 * m - a * b) / c ≤ 27500 := by
      have hc2 : 2 ≤ c := hc'.two_le
      have : (2 * m - a * b) / c ≤ (2 * m - a * b) / 2 := Nat.div_le_div_left hc2 (by decide)
      omega
    have hd' : ((2 * m - a * b) / c).Prime := isPrime27500_sound hd_le hpd
    have hteq : c * ((2 * m - a * b) / c) = 2 * m - a * b := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    dsimp only at hlt
    refine ⟨a * b, c * ((2 * m - a * b) / c), by omega,
      semiprime_of_mul ha hb, semiprime_of_mul hc' hd', by omega⟩

/-- Combined pass over odd numbers 3 + 2*k for k ∈ [lo, lo + 2^d):
returns (count of primes < 27450, all primes in [13, 27449] satisfy hasPair). -/
private def scanTree : ℕ → ℕ → ℕ × Bool
  | 0, k =>
      let m := 3 + 2 * k
      if m < 27450 && isPrime27500 m then
        (1, decide (m < 13) || hasPair m)
      else (0, true)
  | d + 1, k =>
      let r1 := scanTree d k
      let r2 := scanTree d (k + 2 ^ d)
      (r1.1 + r2.1, r1.2 && r2.2)

private lemma scanTree_count : ∀ (d lo : ℕ),
    (scanTree d lo).1 =
      ((Finset.Ico lo (lo + 2 ^ d)).filter (fun k => 3 + 2 * k < 27450 ∧ isPrime27500 (3 + 2 * k) = true)).card
  | 0, lo => by
      simp only [scanTree, pow_zero, Nat.Ico_succ_singleton, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with h <;> simp [Finset.filter_singleton, h]
  | d + 1, lo => by
      simp only [scanTree]
      rw [scanTree_count d lo, scanTree_count d (lo + 2 ^ d)]
      have hdisj : Disjoint
          ((Finset.Ico lo (lo + 2 ^ d)).filter (fun k => 3 + 2 * k < 27450 ∧ isPrime27500 (3 + 2 * k) = true))
          ((Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).filter (fun k => 3 + 2 * k < 27450 ∧ isPrime27500 (3 + 2 * k) = true)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).2
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
        omega
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union]
      congr 2; ext x; simp only [Finset.mem_union, Finset.mem_Ico]
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega

private lemma scanTree_ok : ∀ (d lo : ℕ),
    (scanTree d lo).2 = true →
    ∀ k, lo ≤ k → k < lo + 2 ^ d →
      3 + 2 * k < 27450 → 13 ≤ 3 + 2 * k → isPrime27500 (3 + 2 * k) = true →
      hasPair (3 + 2 * k) = true
  | 0, lo, h, k, h1, h2, hlt, h13, hp => by
      have : k = lo := by omega
      subst this
      simp only [scanTree, hlt, hp, decide_true, Bool.and_self, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hlt13 | hok
      · omega
      · exact hok
  | d + 1, lo, h, k, h1, h2, hlt, h13, hp => by
      simp only [scanTree, Bool.and_eq_true] at h
      by_cases hmid : k < lo + 2 ^ d
      · exact scanTree_ok d lo h.1 k h1 hmid hlt h13 hp
      · exact scanTree_ok d (lo + 2 ^ d) h.2 k (by omega) (by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega) hlt h13 hp

set_option maxHeartbeats 2000000 in
private lemma scan0 : scanTree 12 0 = (1027, true) := by decide
set_option maxHeartbeats 2000000 in
private lemma scan1 : scanTree 12 4096 = (872, true) := by decide
set_option maxHeartbeats 2000000 in
private lemma scan2 : scanTree 12 8192 = (825, true) := by decide
set_option maxHeartbeats 2000000 in
private lemma scan3 : scanTree 12 12288 = (275, true) := by decide

private lemma scanTree_succ (d k : ℕ) :
    scanTree (d + 1) k =
      ((scanTree d k).1 + (scanTree d (k + 2 ^ d)).1,
       (scanTree d k).2 && (scanTree d (k + 2 ^ d)).2) := rfl

private lemma scan_all : scanTree 14 0 = (2999, true) := by
  rw [scanTree_succ 13 0, scanTree_succ 12 0, scanTree_succ 12 (0 + 2 ^ 13)]
  norm_num [scan0, scan1, scan2, scan3]

private lemma nth_prime_le_27449 {n : ℕ} (h3000 : n ≤ 3000) :
    Nat.nth Nat.Prime (n - 1) ≤ 27449 := by
  have hcard : 3000 ≤ Nat.count Nat.Prime 27450 := by
    rw [Nat.count_eq_card_filter_range]
    have hodd_card : ((Finset.Ico 0 (0 + 2 ^ 14)).filter
        (fun k => 3 + 2 * k < 27450 ∧ isPrime27500 (3 + 2 * k) = true)).card = 2999 := by
      rw [← scanTree_count 14 0, scan_all]
    let S := ((Finset.Ico 0 (0 + 2 ^ 14)).filter
      (fun k => 3 + 2 * k < 27450 ∧ isPrime27500 (3 + 2 * k) = true)).image (fun k => 3 + 2 * k)
    have hScard : S.card = 2999 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), hodd_card]
    have h2not : 2 ∉ S := by
      simp only [S, Finset.mem_image, not_exists, not_and]
      intro k _ h; omega
    have hsub : insert 2 S ⊆ (Finset.range 27450).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hp ⊢
      rcases hp with rfl | hS
      · exact ⟨by decide, Nat.prime_two⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hS
        have hkf := (Finset.mem_filter.mp hk).2
        exact ⟨hkf.1, isPrime27500_sound (by omega) hkf.2⟩
    have hcard_ins : (insert 2 S).card = 3000 := by
      rw [Finset.card_insert_of_notMem h2not, hScard]
    rw [← hcard_ins]
    exact Finset.card_le_card hsub
  have hlt : Nat.nth Nat.Prime (n - 1) < 27450 := by
    by_contra hge
    push Not at hge
    have hle := Nat.count_monotone Nat.Prime hge
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hle
    omega
  omega

private lemma nth_prime_ge_13 {n : ℕ} (h5 : 5 < n) : 13 ≤ Nat.nth Nat.Prime (n - 1) := by
  have h5_eq : Nat.nth Nat.Prime 5 = 13 := by
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    rw [← hc]
    exact Nat.nth_count (by decide : Nat.Prime 13)
  have hmono : Nat.nth Nat.Prime 5 ≤ Nat.nth Nat.Prime (n - 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  omega

end OeisA253138R1H1

open OeisA253138R1H1 in
theorem OMA.solution : OMA.R_oeis_a253138_R1.H1 := by
  intro n h5 h3000
  have hge := nth_prime_ge_13 h5
  have hle := nth_prime_le_27449 h3000
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hodd : Nat.nth Nat.Prime (n - 1) % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  let k := (Nat.nth Nat.Prime (n - 1) - 3) / 2
  have heq : 3 + 2 * k = Nat.nth Nat.Prime (n - 1) := by omega
  have hok : hasPair (3 + 2 * k) = true :=
    scanTree_ok 14 0 (congrArg Prod.snd scan_all) k (Nat.zero_le _) (by omega)
      (by omega) (by omega) (isPrime27500_complete (heq.symm ▸ hp))
  rw [heq] at hok
  exact hasPair_sound hge hle hok
