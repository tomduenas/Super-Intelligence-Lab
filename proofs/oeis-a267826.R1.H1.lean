import OMAReductions.R_oeis_a267826_R1

namespace OeisA267826R1H1

private def mask41406 : ℕ := (1 <<< 41406) - 1

private lemma testBit_shift_sub_one (k n : ℕ) : ((1 <<< k) - 1).testBit n = decide (n < k) := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one k n

private lemma testBit_mask41406 (n : ℕ) : mask41406.testBit n = decide (n < 41406) :=
  testBit_shift_sub_one 41406 n

private def addLayer (m c : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => addLayer m c k (acc ||| ((m <<< (c * k ^ 3)) &&& mask41406))

private lemma testBit_addLayer (m c : ℕ) :
    ∀ k acc n, n < 41406 →
      ((addLayer m c k acc).testBit n = true ↔
      acc.testBit n = true ∨ ∃ t < k, c * t ^ 3 ≤ n ∧ m.testBit (n - c * t ^ 3) = true)
  | 0, acc, n, _ => by
      simp [addLayer]
  | k + 1, acc, n, hn => by
      simp only [addLayer]
      rw [testBit_addLayer m c k _ n hn]
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, testBit_mask41406,
        decide_eq_true hn, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
        ge_iff_le, decide_eq_true_eq]
      constructor
      · rintro ((hacc | ⟨hle, hm⟩) | ⟨t, ht, hle, hm⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hle, hm⟩
        · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hle, hm⟩
      · rintro (hacc | ⟨t, ht, hle, hm⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact Or.inr ⟨t, hlt, hle, hm⟩
          · exact Or.inl (Or.inr ⟨hle, hm⟩)

private def m1 : ℕ := addLayer 1 1 35 0
private def m2 : ℕ := addLayer m1 2 28 0
private def m3 : ℕ := addLayer m2 3 24 0
private def m4 : ℕ := addLayer m3 4 22 0

private lemma testBit_m4 {n : ℕ} (hn : n < 41406) :
    m4.testBit n = true ↔ OMA.S_oeis_a267826.Rep n := by
  have h1 : ∀ a < 41406, m1.testBit a = true ↔ ∃ w < 35, w ^ 3 = a := by
    intro a ha
    rw [m1, testBit_addLayer 1 1 35 0 a ha]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, one_mul]
    constructor
    · rintro ⟨w, hw, hle, hbit⟩
      have h0 : a - w ^ 3 = 0 := by
        by_contra hne
        have hpos : 0 < a - w ^ 3 := Nat.pos_of_ne_zero hne
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hbit
        omega
      exact ⟨w, hw, by omega⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw, le_rfl, ?_⟩
      simp
  have h2 : ∀ a < 41406, m2.testBit a = true ↔ ∃ w < 35, ∃ x < 28, w ^ 3 + 2 * x ^ 3 = a := by
    intro a ha
    rw [m2, testBit_addLayer m1 2 28 0 a ha]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨x, hx, hle, hbit⟩
      obtain ⟨w, hw, hw_eq⟩ := (h1 (a - 2 * x ^ 3) (by omega)).mp hbit
      exact ⟨w, hw, x, hx, by omega⟩
    · rintro ⟨w, hw, x, hx, heq⟩
      refine ⟨x, hx, by omega, (h1 (a - 2 * x ^ 3) (by omega)).mpr ⟨w, hw, by omega⟩⟩
  have h3 : ∀ a < 41406, m3.testBit a = true ↔
      ∃ w < 35, ∃ x < 28, ∃ y < 24, w ^ 3 + 2 * x ^ 3 + 3 * y ^ 3 = a := by
    intro a ha
    rw [m3, testBit_addLayer m2 3 24 0 a ha]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨y, hy, hle, hbit⟩
      obtain ⟨w, hw, x, hx, heq⟩ := (h2 (a - 3 * y ^ 3) (by omega)).mp hbit
      exact ⟨w, hw, x, hx, y, hy, by omega⟩
    · rintro ⟨w, hw, x, hx, y, hy, heq⟩
      refine ⟨y, hy, by omega, (h2 (a - 3 * y ^ 3) (by omega)).mpr ⟨w, hw, x, hx, by omega⟩⟩
  rw [m4, testBit_addLayer m3 4 22 0 n hn]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨z, _, hle, hbit⟩
    obtain ⟨w, _, x, _, y, _, heq⟩ := (h3 (n - 4 * z ^ 3) (by omega)).mp hbit
    exact ⟨w, x, y, z, by omega⟩
  · rintro ⟨w, x, y, z, heq⟩
    have hw : w < 35 := by by_contra h; push Not at h; have : 42875 ≤ w ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left h 3); omega
    have hx : x < 28 := by by_contra h; push Not at h; have : 21952 ≤ x ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left h 3); omega
    have hy : y < 24 := by by_contra h; push Not at h; have : 13824 ≤ y ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left h 3); omega
    have hz : z < 22 := by by_contra h; push Not at h; have : 10648 ≤ z ^ 3 := le_trans (by decide) (Nat.pow_le_pow_left h 3); omega
    refine ⟨z, hz, by omega, (h3 (n - 4 * z ^ 3) (by omega)).mpr ⟨w, hw, x, hx, y, hy, by omega⟩⟩

private def missingList : List ℕ := [18, 22, 39, 60, 63, 74, 76, 77, 100, 103, 106, 107, 117, 126, 178, 180, 201, 215, 228, 230, 245, 271, 289, 291, 295, 315, 341, 356, 357, 393, 413, 419, 420, 480, 481, 523, 559, 606, 616, 671, 673, 705, 854, 855, 963, 980, 981, 998, 1103, 1121, 1130, 1298, 1484, 1510, 1643, 1729, 1849, 1916, 1934, 1946, 1950, 1951, 1975, 1991, 2070, 2168, 2506, 2621, 2799, 2836, 2848, 2850, 2965, 3092, 3171, 3182, 3323, 3339, 3393, 3414, 3667, 3788, 3846, 3938, 4094, 4184, 4606, 4981, 4988, 4990, 5310, 5338, 5822, 6130, 6398, 6502, 7419, 7420, 7522, 8119, 9297, 9411, 10185, 10305, 10580, 11267, 11722, 11871, 13465, 13860, 14844, 15928, 15951, 21015, 21053, 22149, 22688, 23884, 27093, 29137, 34974, 41405]

private def listMask : List ℕ → ℕ
  | [] => 0
  | e :: es => (1 <<< e) ||| listMask es

private lemma testBit_listMask : ∀ (L : List ℕ) (n : ℕ),
    (listMask L).testBit n = true ↔ n ∈ L
  | [], n => by simp [listMask]
  | e :: es, n => by
      simp only [listMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, ge_iff_le, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero,
        List.mem_cons]
      rw [testBit_listMask es n]
      constructor
      · rintro (⟨hle, hsub⟩ | hmem)
        · exact Or.inl (by omega)
        · exact Or.inr hmem
      · rintro (rfl | hmem)
        · exact Or.inl ⟨le_rfl, by omega⟩
        · exact Or.inr hmem

private def missingMask : ℕ := listMask missingList

set_option maxHeartbeats 2000000 in
private lemma hcover : m4 ||| missingMask = mask41406 := by decide
set_option maxHeartbeats 2000000 in
private lemma hdisj : m4 &&& missingMask = 0 := by decide
private lemma hnodup : missingList.Nodup := by decide
private lemma hlen : missingList.length = 122 := by decide
private lemma hle : missingList.all (· ≤ 41405) = true := by decide
private lemma h41405 : 41405 ∈ missingList := by decide

private lemma not_rep_iff_mem {n : ℕ} (hn : n ≤ 41405) :
    ¬ OMA.S_oeis_a267826.Rep n ↔ n ∈ missingList := by
  have hn' : n < 41406 := by omega
  rw [← testBit_m4 hn', ← testBit_listMask missingList n]
  have hcov := congrArg (fun x => x.testBit n) hcover
  have hdis := congrArg (fun x => x.testBit n) hdisj
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit, testBit_mask41406,
    decide_eq_true hn'] at hcov hdis
  change m4.testBit n ≠ true ↔ missingMask.testBit n = true
  cases hm : m4.testBit n <;> cases hms : missingMask.testBit n <;> simp_all

theorem h1 : OMA.R_oeis_a267826_R1.H1 := by
  have hset : {n : ℕ | n ≤ 41405 ∧ ¬ OMA.S_oeis_a267826.Rep n} = ↑missingList.toFinset := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hle', hnr⟩
      exact (not_rep_iff_mem hle').mp hnr
    · intro hmem
      have hle' : n ≤ 41405 := by
        have := (List.all_eq_true.mp hle) n hmem
        simpa using this
      exact ⟨hle', (not_rep_iff_mem hle').mpr hmem⟩
  refine ⟨?_, (not_rep_iff_mem le_rfl).mpr h41405⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, hlen]

end OeisA267826R1H1

theorem OMA.solution : OMA.R_oeis_a267826_R1.H1 := OeisA267826R1H1.h1
