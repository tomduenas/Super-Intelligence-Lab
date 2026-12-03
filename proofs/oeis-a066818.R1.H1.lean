import OMAReductions.R_oeis_a066818_R1

namespace OeisA066818R1H1

set_option maxRecDepth 8000

private def sp179 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

private def checkDivs (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => if n < p * p then true else if n % p == 0 then false else checkDivs n rest

private def isPrime32100 (n : ℕ) : Bool := 2 ≤ n && checkDivs n sp179

private lemma sp179_sorted : sp179.Pairwise (· ≤ ·) := by decide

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

private lemma isPrime32100_iff {n : ℕ} (hn : n ≤ 32100) : isPrime32100 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime32100, Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hle : n.minFac ≤ 179 := by nlinarith
    have hmem : n.minFac ∈ sp179 := by
      have hall : ∀ q ∈ Finset.range 180, q.Prime → q ∈ sp179 := by decide
      exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
    exact checkDivs_sound sp179 n sp179_sorted h.2 n.minFac hmem hsq (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isPrime32100, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.two_le, checkDivs_complete sp179 n hp ?_⟩
    have h : ∀ p ∈ sp179, 2 ≤ p := by decide
    exact h

private def isSG (p : ℕ) : Bool := isPrime32100 p && isPrime32100 (2 * p + 1)

private lemma isSG_iff {p : ℕ} (hp : p ≤ 1511) :
    isSG p = true ↔ (p.Prime ∧ (2 * p + 1).Prime) := by
  simp only [isSG, Bool.and_eq_true, isPrime32100_iff (by omega : p ≤ 32100),
    isPrime32100_iff (by omega : 2 * p + 1 ≤ 32100)]

private def sgList : List ℕ := [2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 911, 953, 1013, 1019, 1031, 1049, 1103, 1223, 1229, 1289, 1409, 1439, 1451, 1481, 1499, 1511]
private def sgPref : List ℕ := [0, 2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946]

private lemma sgList_eq_filter : sgList = (List.range 1512).filter isSG := by decide
private lemma sgList_len : sgList.length = 51 := by decide

private lemma sg_eq_get {i : ℕ} (hi : i < 51) :
    OMA.S_oeis_a066818.sg i = sgList[i]'(by rw [sgList_len]; exact hi) := by
  have hi' : i < sgList.length := by rw [sgList_len]; exact hi
  let p := sgList[i]'hi'
  have hp_mem : p ∈ (List.range 1512).filter isSG := by
    rw [← sgList_eq_filter]; exact List.getElem_mem hi'
  have hp_lt : p < 1512 := List.mem_range.mp (List.mem_filter.mp hp_mem).1
  have hp : p.Prime ∧ (2 * p + 1).Prime := (isSG_iff (by omega)).mp (List.mem_filter.mp hp_mem).2
  have hcount : Nat.count (fun q => q.Prime ∧ (2 * q + 1).Prime) p = i := by
    rw [Nat.count_eq_card_filter_range]
    have hnodup : sgList.Nodup := by
      rw [sgList_eq_filter]; exact (List.nodup_range (n := 1512)).filter _
    have hsorted : sgList.Pairwise (· < ·) := by
      rw [sgList_eq_filter]; exact List.pairwise_lt_range.filter _
    have hset : (Finset.range p).filter (fun q => q.Prime ∧ (2 * q + 1).Prime) =
        (sgList.take i).toFinset := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hqp, hq⟩
        have hqmem : q ∈ sgList := by
          rw [sgList_eq_filter, List.mem_filter, List.mem_range]
          exact ⟨by omega, (isSG_iff (by omega)).mpr hq⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqmem
        have hji : j < i := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have := List.pairwise_iff_getElem.mp hsorted i j hi' hj hlt
            omega
        exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
      · intro hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hmem
        have hji : j < i := by omega
        have hjlen : j < sgList.length := by omega
        have hlt : sgList[j] < p := List.pairwise_iff_getElem.mp hsorted j i hjlen hi' hji
        have hqmem : sgList[j] ∈ (List.range 1512).filter isSG := by
          rw [← sgList_eq_filter]; exact List.getElem_mem hjlen
        have hqlt : sgList[j] < 1512 := List.mem_range.mp (List.mem_filter.mp hqmem).1
        exact ⟨hlt, (isSG_iff (by omega)).mp (List.mem_filter.mp hqmem).2⟩
    rw [hset, List.toFinset_card_of_nodup hnodup.take, List.length_take, Nat.min_eq_left (by omega)]
  change Nat.nth (fun q => q.Prime ∧ (2 * q + 1).Prime) i = p
  rw [← hcount]
  exact Nat.nth_count hp

private lemma sgPref_step : ∀ k ∈ Finset.range 51, sgPref[k + 1]! = sgPref[k]! + sgList[k]! := by decide
private lemma sgPref_zero : sgPref[0]! = 0 := by decide

private lemma sum_sg_eq : ∀ k, k ≤ 51 → ∑ i ∈ Finset.range k, OMA.S_oeis_a066818.sg i = sgPref[k]!
  | 0, _ => by rw [sgPref_zero]; simp
  | k + 1, hk => by
      rw [Finset.sum_range_succ, sum_sg_eq k (by omega), sg_eq_get (by omega)]
      have hstep := sgPref_step k (Finset.mem_range.mpr (by omega))
      have hlt : k < sgList.length := by rw [sgList_len]; omega
      simp [hlt] at hstep ⊢
      omega

private def checkOne (n k : ℕ) : Bool :=
  let v := n + sgPref[k]!
  decide (0 < k) && decide (k ≤ 51) && decide (v ≤ 32100) && isPrime32100 v

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n0, k :: rest => checkOne n0 k && checkChunk (n0 + 1) rest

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
    ∃ k : ℕ, 0 < k ∧ (n + ∑ j ∈ Finset.range k, OMA.S_oeis_a066818.sg j).Prime := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨hk0, hk51⟩, hvle⟩, hpr⟩ := h1
  refine ⟨L[i], hk0, ?_⟩
  rw [sum_sg_eq L[i] hk51]
  exact (isPrime32100_iff hvle).mp hpr

private def ch0 : List ℕ := [1, 2, 1, 12, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 6, 1, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 4, 11, 2, 3, 4, 1, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 2, 3, 6, 1, 2, 7, 2, 1, 10, 1, 8, 3, 2, 15, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 4, 1, 4, 11, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 4, 1, 2, 7, 4, 1, 16, 5, 8, 7, 4, 3, 4, 5, 6, 3, 2, 5, 6, 1, 2, 3, 4]
private lemma ok0 : checkChunk 1 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [1, 4, 13, 2, 9, 2, 1, 4, 1, 6, 3, 8, 3, 4, 7, 2, 21, 2, 1, 10, 1, 6, 9, 2, 3, 6, 1, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 6, 5, 2, 3, 4, 1, 4, 13, 2, 15, 2, 1, 4, 1, 8, 3, 8, 3, 6, 5, 2, 3, 2, 1, 4, 1, 2, 7, 2, 1, 6, 1, 6, 7, 8, 3, 4, 7, 6, 43, 2, 5, 4, 1, 6, 9, 4, 3, 12, 13, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 12, 1, 2, 3, 4, 1, 10, 5, 2, 7, 2, 1, 6, 1, 6, 3, 4, 33, 6, 7, 2, 3, 4, 1, 4, 19, 2, 3, 8, 1, 4]
private lemma ok1 : checkChunk 129 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [11, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 10, 1, 12, 3, 2, 3, 6, 1, 2, 13, 2, 1, 6, 1, 8, 3, 20, 21, 4, 5, 2, 43, 4, 1, 4, 5, 6, 7, 4, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 4, 1, 2, 9, 10, 1, 4, 7, 20, 7, 8, 3, 10, 5, 6, 7, 2, 3, 4, 1, 18, 13, 2, 15, 10, 1, 6, 3, 4, 3, 16, 13, 2, 3, 2, 1, 4, 1, 2, 3, 16, 1, 4, 5, 2, 15, 8, 1, 4, 11, 6, 13, 2, 3, 12, 1, 6, 9, 2, 3, 6, 1, 14, 3, 2, 5, 4, 1, 2, 3, 4, 1, 16, 35, 2]
private lemma ok2 : checkChunk 257 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [7, 14, 1, 4, 5, 6, 3, 2, 9, 6, 1, 2, 9, 4, 1, 4, 11, 8, 9, 2, 5, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 4, 3, 16, 11, 2, 7, 2, 1, 6, 1, 8, 3, 2, 5, 4, 1, 2, 3, 4, 1, 4, 5, 2, 13, 4, 1, 6, 7, 6, 3, 2, 3, 28, 1, 2, 3, 2, 1, 18, 1, 2, 7, 8, 1, 4, 11, 6, 3, 4, 15, 10, 7, 2, 13, 8, 1, 4, 5, 8, 3, 2, 9, 6, 1, 2, 7, 4, 1, 6, 17, 8, 3, 2, 11, 6, 1, 2, 3, 4, 1, 4, 5, 2, 7, 8, 1, 12, 37, 8, 3, 14]
private lemma ok3 : checkChunk 385 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [3, 6, 11, 2, 7, 2, 1, 4, 1, 18, 9, 8, 5, 4, 5, 6, 7, 16, 3, 18, 5, 6, 13, 2, 3, 10, 1, 6, 13, 2, 5, 6, 1, 6, 3, 4, 5, 4, 13, 2, 3, 14, 1, 4, 5, 2, 3, 8, 1, 18, 5, 2, 13, 2, 1, 6, 1, 6, 9, 2, 5, 6, 1, 8, 3, 4, 9, 4, 11, 2, 3, 8, 1, 4, 5, 2, 3, 8, 1, 4, 43, 2, 7, 2, 1, 4, 1, 6, 19, 2, 3, 6, 1, 8, 3, 2, 3, 4, 1, 2, 7, 2, 1, 24, 1, 6, 7, 4, 3, 4, 17, 14, 7, 2, 9, 6, 1, 8, 3, 4, 3, 12, 11, 2, 3, 2, 1, 4]
private lemma ok4 : checkChunk 513 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [1, 2, 3, 8, 1, 6, 5, 2, 3, 22, 1, 4, 13, 2, 7, 2, 1, 10, 1, 6, 9, 4, 3, 36, 5, 6, 3, 2, 9, 4, 1, 2, 3, 10, 1, 12, 11, 2, 9, 4, 1, 10, 5, 6, 15, 2, 9, 4, 1, 8, 3, 8, 27, 10, 5, 2, 7, 4, 1, 6, 11, 14, 9, 2, 15, 4, 1, 12, 3, 8, 11, 4, 5, 2, 7, 8, 1, 4, 11, 8, 9, 2, 3, 6, 1, 24, 9, 2, 3, 4, 1, 14, 3, 2, 11, 4, 1, 2, 7, 4, 1, 18, 5, 8, 7, 2, 3, 4, 1, 6, 3, 2, 5, 6, 1, 2, 19, 10, 1, 18, 11, 8, 3, 2, 5, 4, 1, 2]
private lemma ok5 : checkChunk 641 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [7, 8, 1, 16, 7, 8, 13, 4, 3, 10, 5, 6, 9, 2, 5, 6, 1, 6, 3, 4, 9, 4, 17, 2, 7, 16, 1, 24, 7, 12, 3, 4, 3, 4, 13, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6, 5, 2, 3, 2, 1, 16, 1, 2, 7, 2, 1, 12, 1, 18, 3, 8, 11, 4, 5, 2, 21, 4, 1, 4, 5, 12, 9, 4, 3, 12, 11, 6, 3, 2, 3, 12, 1, 2, 3, 2, 1, 4, 1, 2, 9, 4, 1, 4, 5, 6, 13, 4, 3, 6, 7, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6, 1, 2, 7, 8, 1, 4, 23, 12, 19, 4, 15, 10, 5, 6, 7, 8]
private lemma ok6 : checkChunk 769 ch6 = true := by decide
private lemma len6 : ch6.length = 128 := by decide
private def ch7 : List ℕ := [3, 4, 7, 12, 3, 2, 5, 6, 1, 2, 7, 4, 1, 6, 13, 14, 9, 2, 11, 4, 1, 6, 3, 4, 9, 16, 5, 2, 7, 4, 1, 12, 11, 8, 3, 2, 5, 16, 1, 2, 3, 10, 1, 6, 13, 2, 3, 10, 1, 4, 5, 2, 7, 4, 1, 10, 5, 14, 7, 4, 3, 6, 17, 6, 3, 2, 9, 10, 1, 2, 3, 10, 1, 4, 11, 2, 3, 16, 1, 4, 5, 2, 7, 10, 1, 10, 7, 8, 13, 2, 3, 4, 1, 6, 13, 2, 17, 18, 1, 6, 13, 4, 3, 4, 11, 18, 3, 2, 5, 24, 1, 2, 3, 4, 1, 4, 47, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6]
private lemma ok7 : checkChunk 897 ch7 = true := by decide
private lemma len7 : ch7.length = 128 := by decide
private def ch8 : List ℕ := [5, 2, 9, 2, 1, 4, 1, 24, 9, 2, 11, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2, 1, 4, 1, 6, 3, 14, 3, 12, 13, 2, 7, 2, 1, 10, 1, 8, 51, 2, 5, 4, 1, 14, 9, 4, 9, 4, 5, 12, 13, 4, 3, 6, 5, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 6, 1, 2, 3, 10, 1, 4, 11, 2, 3, 10, 1, 4, 7, 2, 13, 20, 1, 4, 5, 8, 9, 2, 3, 6, 1, 8, 7, 2, 3, 6, 1, 8, 7, 2, 15, 12, 1, 6, 19, 4, 9, 4, 13, 8, 7, 8, 5, 12, 29, 6, 3, 4, 3, 6, 7, 2, 15, 2, 1, 4, 1, 8]
private lemma ok8 : checkChunk 1025 ch8 = true := by decide
private lemma len8 : ch8.length = 128 := by decide
private def ch9 : List ℕ := [3, 8, 11, 6, 5, 2, 9, 4, 1, 16, 7, 6, 7, 2, 11, 28, 1, 12, 3, 4, 5, 18, 7, 2, 3, 14, 1, 4, 23, 2, 3, 10, 1, 6, 5, 2, 7, 16, 1, 4, 5, 8, 13, 2, 9, 16, 1, 8, 9, 4, 3, 6, 5, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 4, 11, 2, 3, 10, 1, 22, 13, 2, 15, 2, 1, 4, 1, 6, 9, 2, 5, 6, 1, 20, 9, 4, 3, 10, 11, 8, 9, 2, 5, 6, 1, 6, 3, 16, 15, 28, 5, 2, 13, 4, 1, 4, 5, 8, 9, 4, 5, 12, 35, 8, 3, 4, 3, 4, 11, 2, 3, 2, 1, 4, 1, 2, 3, 4]
private lemma ok9 : checkChunk 1153 ch9 = true := by decide
private lemma len9 : ch9.length = 128 := by decide
private def ch10 : List ℕ := [1, 4, 5, 2, 7, 2, 1, 6, 1, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 9, 8, 1, 4, 11, 6, 3, 20, 3, 16, 7, 2, 7, 2, 1, 10, 1, 8, 9, 2, 5, 10, 1, 6, 13, 10, 5, 10, 11, 8, 7, 14, 11, 6, 5, 14, 7, 4, 15, 18, 13, 8, 7, 4, 9, 12, 11, 6, 3, 4, 33, 6, 5, 2, 3, 10, 1, 4, 19, 2, 3, 8, 1, 6, 7, 2, 7, 10, 1, 16, 7, 6, 7, 2, 9, 4, 1, 6, 13, 8, 5, 10, 5, 6, 9, 4, 3, 12, 23, 8, 31, 2, 5, 12, 1, 6, 3, 8, 17, 4, 5, 2, 13, 4, 1, 4]
private lemma ok10 : checkChunk 1281 ch10 = true := by decide
private lemma len10 : ch10.length = 128 := by decide
private def ch11 : List ℕ := [5, 6, 19, 4, 3, 6, 5, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 37, 2, 7, 14, 1, 4, 5, 8, 3, 2, 3, 10, 1, 2, 9, 2, 1, 4, 1, 8, 7, 2, 5, 12, 1, 6, 9, 4, 3, 4, 17, 14, 7, 2, 5, 4, 1, 6, 3, 4, 3, 16, 23, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 4, 1, 10, 7, 2, 7, 8, 1, 6, 5, 8, 3, 4, 9, 12, 5, 2, 7, 10, 1, 4, 13, 14, 3, 28, 5, 12, 13, 2, 27, 16, 1, 4, 5, 6, 13, 2, 5, 4, 1, 8, 13, 4, 3, 6, 5, 6]
private lemma ok11 : checkChunk 1409 ch11 = true := by decide
private lemma len11 : ch11.length = 128 := by decide
private def ch12 : List ℕ := [9, 2, 3, 6, 1, 8, 3, 2, 11, 4, 1, 2, 3, 4, 1, 30, 5, 2, 7, 8, 1, 4, 11, 12, 3, 2, 5, 6, 1, 2, 15, 10, 1, 12, 17, 24, 3, 2, 5, 4, 1, 2, 7, 4, 1, 22, 5, 6, 7, 4, 3, 4, 17, 6, 3, 2, 5, 6, 1, 2, 3, 4, 1, 4, 11, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 10, 5, 2, 13, 2, 1, 18, 1, 6, 9, 2, 5, 6, 1, 6, 3, 20, 9, 12, 11, 2, 7, 8, 1, 4, 11, 12, 7, 10, 15, 4, 13, 8, 7, 4, 3, 4, 5, 6, 9, 2, 3, 10, 1, 8, 3, 2, 3, 6, 1, 2, 7, 2]
private lemma ok12 : checkChunk 1537 ch12 = true := by decide
private lemma len12 : ch12.length = 128 := by decide
private def ch13 : List ℕ := [1, 24, 1, 6, 7, 20, 15, 4, 7, 6, 7, 4, 5, 4, 5, 6, 9, 14, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2, 15, 2, 1, 40, 1, 12, 3, 4, 9, 4, 5, 2, 25, 8, 1, 16, 5, 6, 3, 4, 3, 6, 5, 2, 7, 2, 1, 4, 1, 8, 3, 10, 15, 4, 11, 2, 9, 10, 1, 4, 5, 8, 15, 2, 3, 4, 1, 8, 21, 2, 3, 10, 1, 8, 7, 2, 3, 6, 1, 14, 7, 2, 11, 4, 1, 6, 7, 10, 9, 4, 7, 8, 7, 4, 3, 4, 11, 30, 15, 2, 3, 6, 1, 14, 3, 2, 3, 4, 1, 2, 13, 2, 1, 22, 1, 6, 9, 4, 3, 10]
private lemma ok13 : checkChunk 1665 ch13 = true := by decide
private lemma len13 : ch13.length = 128 := by decide
private def ch14 : List ℕ := [7, 6, 13, 2, 39, 6, 1, 6, 3, 4, 5, 6, 23, 2, 25, 16, 1, 4, 23, 8, 3, 10, 11, 6, 5, 2, 7, 8, 1, 10, 5, 18, 45, 2, 5, 6, 1, 8, 9, 8, 5, 6, 5, 8, 3, 20, 9, 4, 11, 2, 15, 8, 1, 4, 23, 18, 9, 4, 3, 4, 13, 12, 21, 2, 3, 4, 1, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 16, 1, 2, 7, 2, 1, 6, 1, 6, 3, 4, 9, 10, 7, 2, 7, 4, 1, 46, 5, 12, 3, 4, 9, 12, 11, 2, 3, 10, 1, 6, 13, 2, 3, 10, 1, 6, 5, 2, 21, 4, 1, 4, 7, 6, 7, 8, 47, 18, 11, 6]
private lemma ok14 : checkChunk 1793 ch14 = true := by decide
private lemma len14 : ch14.length = 128 := by decide
private def ch15 : List ℕ := [3, 8, 3, 6, 7, 2, 13, 2, 1, 4, 1, 8, 13, 10, 5, 24, 11, 6, 3, 16, 3, 10, 5, 2, 49, 2, 1, 10, 1, 20, 13, 4, 5, 6, 5, 6, 9, 4, 5, 12, 17, 8, 3, 8, 11, 4, 5, 2, 3, 8, 1, 4, 5, 2, 7, 4, 1, 4, 29, 6, 19, 2, 3, 16, 1, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 4, 1, 2, 7, 10]
private lemma ok15 : checkChunk 1921 ch15 = true := by decide
private lemma len15 : ch15.length = 80 := by decide

lemma solve_all {n : ℕ} (h0 : 0 < n) (h2000 : n ≤ 2000) :
    ∃ k : ℕ, 0 < k ∧ (n + ∑ j ∈ Finset.range k, OMA.S_oeis_a066818.sg j).Prime := by
  have hq : (n - 1) / 128 < 16 := by omega
  generalize hk : (n - 1) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 1 ch0 ok0 (n - 1) (by rw [len0]; omega) (by omega)
  · exact solve_chunk 129 ch1 ok1 (n - 129) (by rw [len1]; omega) (by omega)
  · exact solve_chunk 257 ch2 ok2 (n - 257) (by rw [len2]; omega) (by omega)
  · exact solve_chunk 385 ch3 ok3 (n - 385) (by rw [len3]; omega) (by omega)
  · exact solve_chunk 513 ch4 ok4 (n - 513) (by rw [len4]; omega) (by omega)
  · exact solve_chunk 641 ch5 ok5 (n - 641) (by rw [len5]; omega) (by omega)
  · exact solve_chunk 769 ch6 ok6 (n - 769) (by rw [len6]; omega) (by omega)
  · exact solve_chunk 897 ch7 ok7 (n - 897) (by rw [len7]; omega) (by omega)
  · exact solve_chunk 1025 ch8 ok8 (n - 1025) (by rw [len8]; omega) (by omega)
  · exact solve_chunk 1153 ch9 ok9 (n - 1153) (by rw [len9]; omega) (by omega)
  · exact solve_chunk 1281 ch10 ok10 (n - 1281) (by rw [len10]; omega) (by omega)
  · exact solve_chunk 1409 ch11 ok11 (n - 1409) (by rw [len11]; omega) (by omega)
  · exact solve_chunk 1537 ch12 ok12 (n - 1537) (by rw [len12]; omega) (by omega)
  · exact solve_chunk 1665 ch13 ok13 (n - 1665) (by rw [len13]; omega) (by omega)
  · exact solve_chunk 1793 ch14 ok14 (n - 1793) (by rw [len14]; omega) (by omega)
  · exact solve_chunk 1921 ch15 ok15 (n - 1921) (by rw [len15]; omega) (by omega)

end OeisA066818R1H1

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := fun _ h0 h2000 =>
  OeisA066818R1H1.solve_all h0 h2000
