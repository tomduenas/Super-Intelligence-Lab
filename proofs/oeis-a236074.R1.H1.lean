import OMAReductions.R_oeis_a236074_R1

namespace OeisA236074R1H1

set_option maxRecDepth 8000

private def sp37 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def isPrime1361 (n : ℕ) : Bool :=
  2 ≤ n && sp37.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime1361_iff {n : ℕ} (hn : n ≤ 1361) : isPrime1361 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime1361, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hle : n.minFac ≤ 37 := by nlinarith
    have hmem : n.minFac ∈ sp37 := by
      have hall : ∀ q ∈ Finset.range 38, q.Prime → q ∈ sp37 := by decide
      exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
    rcases h.2 n.minFac hmem with hnot | hmod
    · exact hnot hsq
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isPrime1361, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne]
    refine ⟨hp.two_le, fun p hpmem => ?_⟩
    by_cases hsq : p * p ≤ n
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hp2 : 2 ≤ p := by
        have hall : ∀ q ∈ sp37, 2 ≤ q := by decide
        exact hall p hpmem
      rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself
      · omega
      · subst hself; nlinarith
    · left; exact hsq

private def primes218 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361]

private lemma primes218_eq_filter : primes218 = (List.range 1362).filter isPrime1361 := by decide
private lemma primes218_len : primes218.length = 218 := by decide

private lemma pr_eq_get {k : ℕ} (h1 : 1 ≤ k) (h218 : k ≤ 218) :
    OMA.S_oeis_a236074.pr k = primes218[k - 1]'(by rw [primes218_len]; omega) := by
  let idx := k - 1
  have hidx : idx < primes218.length := by rw [primes218_len]; omega
  let p := primes218[idx]
  have hp_mem : p ∈ (List.range 1362).filter isPrime1361 := by
    rw [← primes218_eq_filter]; exact List.getElem_mem hidx
  have hp_lt : p < 1362 := List.mem_range.mp (List.mem_filter.mp hp_mem).1
  have hp : p.Prime := (isPrime1361_iff (by omega)).mp (List.mem_filter.mp hp_mem).2
  have hcount : Nat.count Nat.Prime p = idx := by
    rw [Nat.count_eq_card_filter_range]
    have hnodup : primes218.Nodup := by
      rw [primes218_eq_filter]; exact (List.nodup_range (n := 1362)).filter _
    have hsorted : primes218.Pairwise (· < ·) := by
      rw [primes218_eq_filter]; exact List.pairwise_lt_range.filter _
    have hset : (Finset.range p).filter Nat.Prime = (primes218.take idx).toFinset := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hrp, hr⟩
        have hrmem : r ∈ primes218 := by
          rw [primes218_eq_filter, List.mem_filter, List.mem_range]
          exact ⟨by omega, (isPrime1361_iff (by omega)).mpr hr⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrmem
        have hji : j < idx := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have := List.pairwise_iff_getElem.mp hsorted idx j hidx hj hlt; omega
        exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
      · intro hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hmem
        have hji : j < idx := by omega
        have hjlen : j < primes218.length := by omega
        have hlt : primes218[j] < p := List.pairwise_iff_getElem.mp hsorted j idx hjlen hidx hji
        have hrmem : primes218[j] ∈ (List.range 1362).filter isPrime1361 := by
          rw [← primes218_eq_filter]; exact List.getElem_mem hjlen
        have hrlt : primes218[j] < 1362 := List.mem_range.mp (List.mem_filter.mp hrmem).1
        exact ⟨hlt, (isPrime1361_iff (by omega)).mp (List.mem_filter.mp hrmem).2⟩
    rw [hset, List.toFinset_card_of_nodup hnodup.take, List.length_take, Nat.min_eq_left (by omega)]
  change Nat.nth Nat.Prime idx = p
  rw [← hcount]
  exact Nat.nth_count hp

private def goodP : List ℕ := [29, 79, 101, 103, 109]

private lemma goodP_ok {q : ℕ} (hq : q ∈ goodP) :
    q.Prime ∧ (OMA.S_oeis_a236074.pr (2 * q) - 2 * OMA.S_oeis_a236074.pr q).Prime ∧
      (OMA.S_oeis_a236074.pr q - 2 * OMA.S_oeis_a236074.pr ((q - 1) / 2)).Prime := by
  simp only [goodP, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218], by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218]⟩
  · exact ⟨by norm_num, by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218], by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218]⟩
  · exact ⟨by norm_num, by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218], by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218]⟩
  · exact ⟨by norm_num, by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218], by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218]⟩
  · exact ⟨by norm_num, by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218], by rw [pr_eq_get (by omega) (by omega), pr_eq_get (by omega) (by omega)]; norm_num [primes218]⟩

private def checkOne (n k : ℕ) : Bool :=
  let q := Nat.totient k + Nat.totient (n - k) / 6 + 1
  decide (0 < k) && decide (k < n) && decide (Nat.totient (n - k) % 6 = 0) && goodP.any (· == q)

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
    0 < OMA.S_oeis_a236074.a n := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨hk0, hkn⟩, hmod⟩, q, hq, hqeq⟩ := h1
  obtain ⟨hp1, hp2, hp3⟩ := goodP_ok hq
  have hp_eq : OMA.S_oeis_a236074.p n L[i] = q := hqeq.symm
  have hP : OMA.S_oeis_a236074.P n L[i] := by
    refine ⟨hk0, hkn, Nat.dvd_of_mod_eq_zero hmod, ?_, ?_, ?_⟩ <;> rw [hp_eq] <;> assumption
  have hfin : {t : ℕ | OMA.S_oeis_a236074.P n t}.Finite :=
    (Set.finite_lt_nat n).subset (fun _ ht => ht.2.1)
  exact (Set.ncard_pos hfin).mpr ⟨L[i], hP⟩

private def ch0 : List ℕ := [39, 19, 35, 11, 48, 46, 26, 52, 28, 27, 32, 17, 25, 25, 22, 13, 36, 17, 40, 52, 23, 33, 42, 21, 19, 52, 19, 11, 26, 56, 28, 44, 23, 72, 27, 17, 54, 46, 22, 44, 40, 15, 16, 3, 4, 38, 6, 1, 2, 13, 24, 7, 17, 9, 16, 3, 4, 21, 6, 54, 33, 32, 18, 32, 25, 11, 48, 32, 30, 34, 73, 40, 33, 5, 16, 38, 8, 48, 10, 48, 12, 15, 16, 11, 33, 59, 20, 159, 19, 50, 13, 7, 95, 9, 22, 44, 27, 7, 14, 9, 19, 50, 18, 26, 13, 28, 28, 5, 18, 83, 8, 152, 10, 36, 12, 61, 17, 26, 25, 28, 13, 48, 17, 3, 4, 59, 6, 1]
set_option maxHeartbeats 2000000 in
private lemma ok0 : checkChunk 117 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [2, 15, 16, 32, 24, 26, 13, 28, 141, 32, 24, 34, 67, 83, 15, 16, 30, 34, 15, 16, 119, 28, 115, 20, 17, 41, 89, 24, 13, 30, 7, 48, 9, 5, 61, 42, 8, 14, 10, 32, 12, 18, 17, 22, 67, 5, 172, 40, 8, 60, 10, 36, 5, 79, 153, 8, 5, 10, 59, 8, 89, 10, 59, 12, 5, 24, 82, 8, 97, 10, 94, 12, 3, 4, 3, 4, 104, 6, 8, 16, 10, 16, 1, 2, 7, 20, 9, 24, 21, 24, 11, 14, 67, 26, 110, 18, 3, 4, 77, 6, 59, 22, 79, 36, 13, 71, 141, 73, 11, 31, 87, 95, 21, 57, 89, 23, 132, 26, 115, 22, 15, 16, 53, 67, 5, 20, 79, 8]
set_option maxHeartbeats 2000000 in
private lemma ok1 : checkChunk 245 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [13, 10, 5, 12, 76, 8, 85, 10, 15, 12, 46, 47, 5, 20, 15, 8, 11, 10, 53, 12, 44, 43, 129, 24, 68, 49, 50, 22, 77, 30, 13, 47, 32, 69, 34, 111, 7, 13, 9, 16, 40, 41, 66, 14, 73, 21, 77, 11, 7, 19, 9, 37, 28, 19, 62, 14, 92, 27, 22, 18, 13, 27, 47, 15, 5, 25, 42, 7, 20, 9, 5, 12, 24, 8, 14, 10, 5, 12, 18, 8, 91, 10, 59, 12, 44, 21, 71, 3, 4, 29, 6, 1, 2, 10, 94, 12, 92, 20, 74, 51, 5, 24, 104, 8, 3, 4, 42, 6, 54, 13, 62, 75, 49, 24, 1, 2, 16, 9, 58, 30, 20, 19, 14, 39, 24, 57, 18, 59]
set_option maxHeartbeats 2000000 in
private lemma ok2 : checkChunk 373 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [80, 27, 30, 31, 36, 37, 73, 51, 5, 29, 42, 8, 16, 10, 74, 12, 20, 7, 71, 9, 24, 37, 47, 35, 14, 11, 30, 31, 18, 55, 95, 63, 75, 45, 62, 47, 22, 57, 58, 29, 52, 31, 49, 63, 5, 88, 71, 8, 61, 10, 5, 7, 80, 8, 16, 10, 61, 12, 14, 19, 43, 19, 18, 33, 52, 33, 26, 17, 28, 19, 44, 65, 46, 29, 5, 17, 36, 8, 38, 10, 38, 5, 32, 7, 8, 9, 10, 35, 12, 13, 14, 39, 34, 35, 18, 45, 38, 21, 40, 11, 62, 13, 26, 3, 4, 25, 6, 1, 2, 13, 22, 45, 36, 33, 26, 13, 16, 21, 38, 7, 20, 9, 26, 21, 24, 15, 14, 17]
set_option maxHeartbeats 2000000 in
private lemma ok3 : checkChunk 501 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [26, 98, 18, 23, 22, 5, 5, 7, 8, 8, 10, 10, 12, 12, 14, 1, 2, 19, 18, 15, 16, 21, 28, 17, 20, 15, 16, 19, 24, 37, 20, 57, 53, 27, 24, 7, 36, 9, 32, 23, 30, 19, 14, 7, 38, 3, 4, 39, 6, 27, 10, 45, 12, 45, 18, 5, 48, 7, 8, 9, 10, 3, 4, 13, 6, 5, 24, 31, 8, 29, 10, 21, 12, 27, 49, 52, 26, 11, 28, 56, 43, 3, 4, 17, 6, 57, 20, 41, 22, 43, 24, 27, 42, 15, 16, 49, 30, 39, 20, 7, 34, 9, 24, 45, 49, 23, 14, 43, 30, 23, 18, 25, 43, 31, 19, 29, 43, 23, 49, 7, 95, 9, 27, 3, 4, 96, 6, 33]
set_option maxHeartbeats 2000000 in
private lemma ok4 : checkChunk 629 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [46, 3, 4, 102, 6, 38, 17, 66, 41, 19, 43, 75, 46, 15, 16, 25, 49, 27, 20, 128, 23, 3, 4, 33, 6, 47, 53, 7, 30, 9, 41, 53, 61, 5, 14, 62, 8, 48, 10, 98, 12, 57, 24, 17, 47, 19, 62, 63, 30, 29, 13, 31, 13, 27, 37, 88, 37, 13, 21, 140, 21, 13, 57, 26, 38, 21, 40, 11, 19, 7, 26, 9, 11, 25, 26, 19, 14, 21, 11, 42, 18, 33, 26, 22, 27, 11, 42, 38, 44, 15, 16, 11, 36, 5, 20, 38, 8, 98, 10, 7, 12, 9, 15, 16, 30, 7, 14, 9, 16, 24, 18, 24, 14, 44, 40, 30, 7, 30, 9, 50, 41, 3, 4, 7, 6, 9, 10, 18]
set_option maxHeartbeats 2000000 in
private lemma ok5 : checkChunk 757 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [12, 13, 13, 64, 57, 15, 16, 37, 51, 21, 20, 82, 5, 64, 24, 8, 28, 10, 31, 12, 30, 38, 31, 54, 36, 13, 37, 3, 4, 68, 6, 42, 3, 4, 3, 4, 29, 6, 26, 15, 16, 62, 1, 2, 20, 9, 57, 128, 24, 7, 14, 9, 34, 23, 18, 25, 14, 39, 31, 5, 18, 74, 8, 33, 10, 58, 12, 7, 39, 9, 39, 74, 54, 74, 14, 76, 15, 16, 18, 26, 50, 3, 4, 52, 6, 24, 9, 56, 58, 5, 37, 7, 8, 9, 10, 18, 12, 13, 14, 68, 61, 70, 18, 38, 25, 21, 29, 78, 29, 78, 7, 80, 9, 11, 23, 25]
set_option maxHeartbeats 2000000 in
private lemma ok6 : checkChunk 885 ch6 = true := by decide
private lemma len6 : ch6.length = 116 := by decide

lemma solve_all {n : ℕ} (h116 : 116 < n) (h1000 : n ≤ 1000) : 0 < OMA.S_oeis_a236074.a n := by
  have hq : (n - 117) / 128 < 7 := by omega
  generalize hk : (n - 117) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 117 ch0 ok0 (n - 117) (by rw [len0]; omega) (by omega)
  · exact solve_chunk 245 ch1 ok1 (n - 245) (by rw [len1]; omega) (by omega)
  · exact solve_chunk 373 ch2 ok2 (n - 373) (by rw [len2]; omega) (by omega)
  · exact solve_chunk 501 ch3 ok3 (n - 501) (by rw [len3]; omega) (by omega)
  · exact solve_chunk 629 ch4 ok4 (n - 629) (by rw [len4]; omega) (by omega)
  · exact solve_chunk 757 ch5 ok5 (n - 757) (by rw [len5]; omega) (by omega)
  · exact solve_chunk 885 ch6 ok6 (n - 885) (by rw [len6]; omega) (by omega)

end OeisA236074R1H1

theorem OMA.solution : OMA.R_oeis_a236074_R1.H1 := fun _ h116 h1000 =>
  OeisA236074R1H1.solve_all h116 h1000
