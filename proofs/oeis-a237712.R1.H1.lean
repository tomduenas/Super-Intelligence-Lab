import OMAReductions.R_oeis_a237712_R1

namespace OeisA237712R1H1

set_option maxRecDepth 8000

private def sp397 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]

private def checkDivs (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => if n < p * p then true else if n % p == 0 then false else checkDivs n rest

private def isPrime156k (n : ℕ) : Bool := 2 ≤ n && checkDivs n sp397

private lemma sp397_sorted : sp397.Pairwise (· ≤ ·) := by decide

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

private lemma isPrime156k_iff {n : ℕ} (hn : n ≤ 156000) : isPrime156k n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime156k, Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hle : n.minFac ≤ 397 := by nlinarith
    have hmem : n.minFac ∈ sp397 := by
      have hall : ∀ q ∈ Finset.range 398, q.Prime → q ∈ sp397 := by decide
      exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
    exact checkDivs_sound sp397 n sp397_sorted h.2 n.minFac hmem hsq (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isPrime156k, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.two_le, checkDivs_complete sp397 n hp ?_⟩
    have h : ∀ p ∈ sp397, 2 ≤ p := by decide
    exact h

/-- Count primes in (a, a + len] using isPrime156k. -/
private def countSpan (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => countSpan a m + if isPrime156k (a + m + 1) then 1 else 0

private lemma primeCounting_add_eq (a : ℕ) : ∀ (len : ℕ), a + len ≤ 156000 →
    Nat.primeCounting (a + len) = Nat.primeCounting a + countSpan a len
  | 0, _ => by simp [countSpan]
  | m + 1, hle => by
      have ih := primeCounting_add_eq a m (by omega)
      have hsucc : a + (m + 1) = (a + m) + 1 := by omega
      rw [hsucc, Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
        ← Nat.primeCounting', ← Nat.primeCounting, ih, countSpan]
      have hiff : isPrime156k (a + m + 1) = true ↔ Nat.Prime (a + m + 1) :=
        isPrime156k_iff (by omega)
      by_cases hp : Nat.Prime (a + m + 1)
      · have ht : isPrime156k (a + m + 1) = true := hiff.mpr hp
        simp only [hp, ht, ↓reduceIte]; omega
      · have hf : isPrime156k (a + m + 1) = false := Bool.eq_false_iff.mpr (fun h => hp (hiff.mp h))
        simp only [hp, hf, Bool.false_eq_true, ↓reduceIte]; omega

private def piCP : List ℕ := [0, 54, 97, 135, 172, 207, 242, 278, 309, 342, 375, 409, 439, 468, 502, 532, 564, 594, 623, 651, 685, 708, 739, 775, 801, 834, 857, 889, 916, 941, 973, 1002, 1028, 1057, 1084, 1113, 1142, 1173, 1199, 1229, 1254, 1283, 1310, 1336, 1362, 1389, 1409, 1440, 1469, 1498, 1526, 1555, 1580, 1605, 1633, 1659, 1681, 1709, 1739, 1764, 1794, 1820, 1848, 1877, 1900, 1924, 1948, 1975, 2002, 2029, 2053, 2082, 2110, 2133, 2154, 2176, 2205, 2231, 2257, 2286, 2312, 2334, 2360, 2388, 2413, 2441, 2466, 2493, 2517, 2546, 2571, 2597, 2618, 2647, 2676, 2701, 2725, 2745, 2769, 2795, 2818, 2845, 2870, 2896, 2918, 2948, 2975, 2993, 3016, 3045, 3070, 3092, 3124, 3149, 3172, 3199, 3221, 3242, 3267, 3288, 3314, 3338, 3365, 3388, 3414, 3432, 3459, 3489, 3512, 3540, 3562, 3590, 3619, 3642, 3666, 3692, 3716, 3738, 3764, 3788, 3808, 3833, 3857, 3882, 3908, 3934, 3958, 3985, 4006, 4025, 4052, 4072, 4098, 4124, 4150, 4172, 4197, 4222, 4240, 4263, 4288, 4314, 4337, 4363, 4391, 4417, 4446, 4471, 4495, 4515, 4535, 4557, 4583, 4611, 4631, 4656, 4678, 4700, 4723, 4746, 4767, 4791, 4815, 4840, 4858, 4883, 4908, 4934, 4956, 4977, 5002, 5029, 5051, 5075, 5100, 5124, 5152, 5175, 5196, 5216, 5239, 5265, 5291, 5315, 5339, 5358, 5384, 5407, 5432, 5453, 5477, 5503, 5520, 5548, 5573, 5593, 5616, 5637, 5662, 5688, 5711, 5737, 5763, 5788, 5814, 5835, 5862, 5885, 5908, 5932, 5949, 5979, 6003, 6028, 6050, 6073, 6094, 6116, 6141, 6160, 6179, 6208, 6226, 6253, 6270, 6294, 6316, 6336, 6363, 6393, 6413, 6434, 6453, 6474, 6495, 6521, 6542, 6572, 6595, 6613, 6636, 6658, 6682, 6706, 6734, 6757, 6780, 6799, 6820, 6842, 6864, 6885, 6906, 6927, 6951, 6976, 6999, 7020, 7047, 7074, 7095, 7120, 7145, 7166, 7190, 7215, 7234, 7255, 7281, 7300, 7325, 7347, 7371, 7393, 7416, 7437, 7465, 7487, 7508, 7531, 7550, 7573, 7595, 7622, 7649, 7669, 7691, 7712, 7733, 7752, 7777, 7799, 7824, 7844, 7870, 7890, 7915, 7942, 7965, 7986, 8009, 8034, 8057, 8081, 8103, 8120, 8148, 8168, 8187, 8211, 8235, 8257, 8277, 8302, 8321, 8345, 8363, 8388, 8413, 8434, 8453, 8476, 8499, 8527, 8548, 8563, 8580, 8605, 8630, 8651, 8677, 8700, 8727, 8748, 8771, 8791, 8812, 8837, 8859, 8877, 8899, 8928, 8951, 8978, 9000, 9023, 9043, 9065, 9087, 9111, 9132, 9155, 9180, 9206, 9228, 9252, 9271, 9295, 9315, 9340, 9357, 9378, 9399, 9423, 9439, 9463, 9485, 9510, 9533, 9556, 9580, 9598, 9618, 9642, 9663, 9685, 9708, 9733, 9756, 9782, 9805, 9829, 9847, 9866, 9886, 9906, 9924, 9952, 9971, 9995, 10021, 10037, 10062, 10085, 10105, 10124, 10151, 10175, 10198, 10219, 10236, 10255, 10278, 10302, 10324, 10343, 10369, 10391, 10416, 10435, 10460, 10477, 10499, 10519, 10543, 10565, 10585, 10611, 10630, 10657, 10674, 10690, 10721, 10744, 10761, 10781, 10804, 10824, 10846, 10868, 10888, 10909, 10930, 10961, 10981, 11002, 11021, 11044, 11066, 11087, 11110, 11135, 11156, 11174, 11196, 11217, 11240, 11257, 11282, 11306, 11328, 11346, 11371, 11399, 11419, 11445, 11462, 11487, 11510, 11534, 11554, 11575, 11593, 11619, 11641, 11662, 11684, 11704, 11729, 11749, 11772, 11794, 11816, 11837, 11859, 11881, 11900, 11917, 11939, 11967, 11987, 12006, 12033, 12055, 12079, 12099, 12125, 12145, 12163, 12186, 12211, 12232, 12251, 12271, 12291, 12314, 12333, 12355, 12376, 12403, 12425, 12447, 12466, 12488, 12507, 12533, 12549, 12569, 12589, 12613, 12641, 12662, 12680, 12708, 12732, 12754, 12777, 12799, 12819, 12839, 12861, 12884, 12907, 12926, 12941, 12969, 12990, 13011, 13032, 13054, 13080, 13099, 13125, 13143, 13169, 13192, 13212, 13233]

private lemma piCP_zero : piCP[0]! = 0 := by decide

private def checkPiBlocks : ℕ → ℕ → Bool
  | _, 0 => true
  | j, c + 1 =>
      decide (piCP[j + 1]! = piCP[j]! + countSpan (256 * j) 256) &&
      checkPiBlocks (j + 1) c

private lemma checkPiBlocks_get : ∀ (j0 c : ℕ),
    checkPiBlocks j0 c = true → ∀ i, i < c →
      piCP[j0 + i + 1]! = piCP[j0 + i]! + countSpan (256 * (j0 + i)) 256
  | _, 0, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | j0, c + 1, h, 0, _ => by
      simp only [checkPiBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | j0, c + 1, h, i + 1, hi => by
      simp only [checkPiBlocks, Bool.and_eq_true] at h
      have ih := checkPiBlocks_get (j0 + 1) c h.2 i (by omega)
      have heq : j0 + 1 + i = j0 + (i + 1) := by omega
      simpa [heq] using ih

set_option maxHeartbeats 2000000 in
private lemma piGrp0 : checkPiBlocks 0 64 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma piGrp1 : checkPiBlocks 64 64 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma piGrp2 : checkPiBlocks 128 64 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma piGrp3 : checkPiBlocks 192 64 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma piGrp4 : checkPiBlocks 256 64 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma piGrp5 : checkPiBlocks 320 64 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma piGrp6 : checkPiBlocks 384 64 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma piGrp7 : checkPiBlocks 448 64 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma piGrp8 : checkPiBlocks 512 45 = true := by decide

private lemma piCP_step {j : ℕ} (hj : j < 557) :
    piCP[j + 1]! = piCP[j]! + countSpan (256 * j) 256 := by
  have hq : j / 64 < 9 := by omega
  generalize hk : j / 64 = k at hq
  interval_cases k
  · simpa [show 0 + (j - 0) = j by omega] using checkPiBlocks_get 0 64 piGrp0 (j - 0) (by omega)
  · simpa [show 64 + (j - 64) = j by omega] using checkPiBlocks_get 64 64 piGrp1 (j - 64) (by omega)
  · simpa [show 128 + (j - 128) = j by omega] using checkPiBlocks_get 128 64 piGrp2 (j - 128) (by omega)
  · simpa [show 192 + (j - 192) = j by omega] using checkPiBlocks_get 192 64 piGrp3 (j - 192) (by omega)
  · simpa [show 256 + (j - 256) = j by omega] using checkPiBlocks_get 256 64 piGrp4 (j - 256) (by omega)
  · simpa [show 320 + (j - 320) = j by omega] using checkPiBlocks_get 320 64 piGrp5 (j - 320) (by omega)
  · simpa [show 384 + (j - 384) = j by omega] using checkPiBlocks_get 384 64 piGrp6 (j - 384) (by omega)
  · simpa [show 448 + (j - 448) = j by omega] using checkPiBlocks_get 448 64 piGrp7 (j - 448) (by omega)
  · simpa [show 512 + (j - 512) = j by omega] using checkPiBlocks_get 512 45 piGrp8 (j - 512) (by omega)

private lemma piCP_eq : ∀ j, j ≤ 557 → piCP[j]! = Nat.primeCounting (256 * j)
  | 0, _ => by rw [piCP_zero]; decide
  | j + 1, hj => by
      rw [piCP_step (by omega), piCP_eq j (by omega)]
      have heq : 256 * (j + 1) = 256 * j + 256 := by omega
      rw [heq, primeCounting_add_eq (256 * j) 256 (by omega)]

private def piFast (x : ℕ) : ℕ := piCP[x / 256]! + countSpan (256 * (x / 256)) (x % 256)

private lemma piFast_eq {x : ℕ} (hx : x ≤ 142437) : piFast x = Nat.primeCounting x := by
  unfold piFast
  rw [piCP_eq (x / 256) (by omega), ← primeCounting_add_eq (256 * (x / 256)) (x % 256) (by omega)]
  congr 1; omega

private def checkOne (n k : ℕ) : Bool :=
  let kn := k * n
  let val := kn + piFast kn
  decide (0 < k) && decide (k < n) && decide (kn ≤ 142437) &&
  decide (val ≤ 156000) && isPrime156k val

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
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (k * n + Nat.primeCounting (k * n)).Prime := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨hk0, hkn⟩, hknle⟩, hvalle⟩, hpr⟩ := h1
  refine ⟨L[i], hk0, hkn, ?_⟩
  rw [← piFast_eq hknle]
  exact (isPrime156k_iff hvalle).mp hpr

private def ch0 : List ℕ := [2, 1, 4, 1, 7, 5, 1, 1, 2, 3, 2, 7, 2, 3, 8, 1, 5, 11, 9, 15, 2, 3, 1, 5, 13, 5, 1, 7, 12, 2, 1, 5, 2, 5, 4, 5, 2, 2, 13, 1, 12, 21, 6, 3, 12, 8, 1, 12, 3, 1, 13, 1, 12, 8, 10, 1, 5, 22, 13, 1, 21, 13, 6, 8, 1, 32, 3, 4, 3, 5, 1, 3, 5, 1, 2, 1, 18, 11, 1, 6, 1, 8, 10, 1, 15, 3, 6, 7, 24, 35, 3, 5, 32, 3, 6, 1, 4, 8, 1, 13, 6, 7, 2, 6, 1, 2, 10, 7, 2, 13, 6, 3, 4, 1, 5, 1, 11, 5, 15, 3, 11, 14, 10, 2, 3, 1, 14, 4]
set_option maxHeartbeats 2000000 in
private lemma ok0 : checkChunk 6 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [7, 1, 3, 3, 4, 1, 8, 7, 16, 2, 2, 1, 2, 1, 9, 5, 4, 40, 4, 3, 9, 1, 8, 2, 6, 4, 1, 4, 1, 9, 9, 25, 6, 2, 11, 5, 3, 18, 1, 10, 4, 9, 5, 33, 4, 5, 18, 1, 4, 10, 3, 1, 10, 1, 12, 19, 46, 2, 9, 8, 9, 1, 16, 5, 7, 9, 3, 8, 4, 4, 2, 1, 4, 12, 4, 26, 10, 6, 3, 17, 8, 4, 1, 3, 3, 23, 4, 10, 1, 1, 5, 3, 5, 2, 1, 3, 21, 1, 3, 6, 9, 29, 2, 4, 16, 2, 8, 8, 22, 8, 10, 16, 6, 12, 16, 4, 14, 5, 19, 1, 7, 2, 5, 3, 1, 14, 2, 17]
set_option maxHeartbeats 2000000 in
private lemma ok1 : checkChunk 134 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [1, 4, 7, 4, 2, 14, 6, 14, 5, 18, 14, 1, 4, 15, 2, 29, 1, 9, 4, 5, 8, 4, 8, 37, 1, 27, 1, 14, 10, 6, 1, 5, 11, 4, 12, 1, 15, 3, 2, 17, 20, 4, 2, 1, 19, 5, 6, 6, 1, 3, 4, 5, 1, 5, 3, 1, 2, 4, 4, 9, 2, 1, 6, 4, 7, 2, 19, 3, 29, 26, 3, 2, 1, 14, 10, 9, 16, 3, 18, 1, 9, 3, 5, 9, 5, 4, 2, 1, 6, 1, 19, 5, 17, 16, 2, 37, 16, 1, 9, 1, 5, 26, 2, 2, 5, 8, 3, 4, 1, 6, 5, 8, 29, 1, 6, 2, 21, 23, 23, 10, 1, 11, 5, 1, 4, 1, 48, 4]
set_option maxHeartbeats 2000000 in
private lemma ok2 : checkChunk 262 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [1, 2, 8, 12, 5, 5, 35, 9, 12, 2, 11, 2, 4, 6, 2, 8, 2, 21, 1, 3, 22, 1, 2, 40, 6, 6, 2, 5, 13, 2, 5, 1, 3, 16, 20, 33, 17, 1, 4, 22, 2, 4, 4, 26, 10, 8, 11, 1, 12, 3, 2, 11, 5, 2, 3, 23, 19, 10, 7, 5, 3, 4, 4, 21, 1, 3, 32, 9, 7, 1, 11, 5, 3, 5, 3, 4, 3, 4, 6, 2, 21, 19, 1, 14, 2, 7, 8, 3, 1, 1, 4, 12, 4, 10, 11, 1, 4, 3, 5, 3, 8, 11, 3, 1, 6, 28, 8, 19, 2, 4, 7, 8, 13, 1, 20, 1, 2, 40, 13, 5, 1, 11, 4, 6, 12, 25, 1, 18]
set_option maxHeartbeats 2000000 in
private lemma ok3 : checkChunk 390 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [7, 6, 1, 1, 16, 23, 2, 3, 2, 2, 7, 6, 2, 11, 1, 12, 7, 17, 3, 9, 7, 6, 6, 1, 9, 1, 7, 33, 25, 2, 2, 17, 8, 27, 1, 2, 21, 7, 22, 1, 12, 1, 2, 19, 3, 11, 4, 2, 2, 14, 4, 1, 38, 7, 1, 6, 25, 23, 3, 1, 7, 5, 5, 9, 3, 7, 8, 1, 20, 2, 33, 8, 2, 39, 6, 1, 27, 19, 28, 3, 9, 9, 1, 2, 9, 7, 10, 27, 2, 5, 1, 15, 3, 6, 10, 12, 4, 1, 3, 4, 3, 1, 3, 4, 2, 6, 2, 1, 9, 14, 14, 1, 16, 28, 4, 2, 8, 6, 1, 3, 2, 11, 2, 1, 8, 16, 1, 2]
set_option maxHeartbeats 2000000 in
private lemma ok4 : checkChunk 518 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [9, 10, 3, 9, 2, 1, 14, 15, 1, 24, 16, 8, 12, 14, 17, 5, 13, 8, 17, 5, 1, 10, 2, 3, 7, 2, 5, 4, 15, 1, 8, 2, 39, 7, 9, 4, 5, 17, 7, 1, 7, 1, 17, 6, 7, 13, 5, 2, 2, 3, 1, 24, 1, 2, 3, 1, 3, 1, 14, 13, 3, 2, 16, 9, 8, 4, 1, 41, 22, 8, 8, 19, 2, 23, 14, 4, 18, 9, 6, 1, 13, 6, 1, 10, 1, 7, 21, 1, 4, 22, 10, 6, 2, 8, 28, 4, 3, 2, 9, 1, 4, 7, 15, 1, 39, 2, 3, 17, 1, 8, 23, 11, 13, 6, 26, 11, 5, 6, 5, 8, 11, 15, 4, 6, 10, 1, 2, 2]
set_option maxHeartbeats 2000000 in
private lemma ok5 : checkChunk 646 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [1, 11, 24, 5, 2, 4, 23, 9, 1, 17, 4, 19, 6, 3, 17, 10, 16, 1, 38, 3, 5, 7, 6, 8, 1, 3, 10, 57, 1, 7, 2, 6, 3, 9, 1, 2, 4, 2, 1, 6, 11, 10, 35, 11, 6, 17, 11, 2, 18, 14, 1, 5, 20, 1, 3, 8, 3, 14, 1, 8, 16, 2, 8, 3, 1, 25, 4, 10, 23, 2, 2, 1, 8, 13, 10, 14, 23, 1, 11, 13, 16, 40, 2, 6, 11, 4, 1, 9, 2, 1, 2, 2, 13, 10, 5, 1, 4, 1, 6, 2, 10, 4, 6, 2, 2, 3, 1, 1, 9, 10, 6, 9, 1, 19, 4, 2, 88, 9, 18, 3, 5, 1, 5, 1, 5, 3, 38, 2]
set_option maxHeartbeats 2000000 in
private lemma ok6 : checkChunk 774 ch6 = true := by decide
private lemma len6 : ch6.length = 128 := by decide
private def ch7 : List ℕ := [2, 6, 2, 2, 21, 9, 1, 39, 5, 9, 16, 1, 5, 2, 6, 7, 19, 24, 8, 7, 5, 9, 2, 31, 11, 2, 9, 1, 2, 4, 12, 1, 2, 1, 3, 2, 1, 6, 23, 11, 11, 1, 12, 43, 7, 3, 1, 7, 14, 10, 4, 10, 11, 1, 22, 2, 4, 15, 2, 1, 6, 3, 2, 3, 5, 6, 13, 6, 3, 2, 2, 7, 2, 3, 14, 2, 7, 4, 4, 6, 7, 3, 17, 1, 2, 1, 3, 9, 14, 2, 4, 65, 13, 5, 1, 5, 2, 11, 5, 11, 4, 1, 10, 9, 8, 6, 10, 3, 4, 3, 1, 9, 20, 9, 12, 1, 3, 4, 6, 1, 7, 11, 2, 14, 3, 4, 6, 1]
set_option maxHeartbeats 2000000 in
private lemma ok7 : checkChunk 902 ch7 = true := by decide
private lemma len7 : ch7.length = 128 := by decide
private def ch8 : List ℕ := [18, 8, 7, 2, 9, 3, 7, 8, 3, 13, 4, 5, 1, 7, 8, 20, 12, 9, 1, 3, 2, 11, 1, 2, 1, 11, 51, 9, 3, 2, 1, 2, 17, 19, 2, 12, 6, 35, 14, 1, 28, 13, 19, 5, 8, 17, 8, 9, 3, 1, 3, 7, 4, 7, 10, 4, 4, 20, 31, 13, 19, 16, 18, 11, 1, 5, 1, 2, 14, 1, 4, 3, 18, 8, 1, 2, 1, 7, 13, 5, 11, 1, 11, 2, 9, 1, 6, 3, 6, 40, 1, 5, 10, 4, 3, 3, 20, 4, 2, 2, 1, 14, 1, 3, 7, 36, 2, 10, 1, 42, 19, 2, 7, 28, 5, 25, 3, 8, 28, 8, 16, 4, 4, 11, 20, 10, 7, 42]
set_option maxHeartbeats 2000000 in
private lemma ok8 : checkChunk 1030 ch8 = true := by decide
private lemma len8 : ch8.length = 128 := by decide
private def ch9 : List ℕ := [10, 7, 3, 14, 16, 4, 16, 10, 9, 20, 4, 1, 16, 2, 10, 2, 1, 10, 23, 12, 4, 4, 1, 23, 39, 7, 3, 5, 5, 4, 23, 37, 14, 3, 14, 3, 4, 31, 5, 3, 15, 4, 31, 23, 1, 7, 6, 2, 7, 3, 5, 2, 15, 8, 1, 20, 8, 6, 12, 4, 13, 22, 2, 7, 3, 1, 5, 7, 6, 1, 2, 3, 13, 1, 3, 12, 2, 7, 2, 3, 6, 16, 4, 15, 2, 10, 1, 2, 3, 2, 1, 1, 4, 16, 7, 5, 7, 1, 7, 10, 11, 51, 8, 14, 14, 9, 2, 4, 1, 5, 4, 6, 3, 23, 9, 10, 8, 11, 1, 1, 9, 6, 1, 9, 1, 14, 4, 1]
set_option maxHeartbeats 2000000 in
private lemma ok9 : checkChunk 1158 ch9 = true := by decide
private lemma len9 : ch9.length = 128 := by decide
private def ch10 : List ℕ := [8, 11, 13, 2, 1, 3, 18, 4, 5, 3, 2, 29, 5, 10, 1, 10, 11, 75, 7, 7, 9, 11, 4, 1, 12, 11, 8, 8, 4, 2, 6, 1, 7, 22, 23, 9, 6, 6, 10, 15, 4, 2, 14, 10, 10, 4, 1, 3, 5, 17, 1, 2, 12, 18, 26, 9, 1, 14, 16, 8, 2, 5, 8, 7, 1, 7, 4, 22, 1, 8, 21, 19, 13, 7, 21, 1, 2, 3, 8, 1, 22, 8, 17, 2, 11, 3, 7, 4, 4, 3, 11, 1, 3, 22, 8, 10, 7, 20, 7, 7, 1, 23, 1, 8, 10, 6, 1, 9, 12, 3, 5, 5, 1, 1, 16, 14, 6, 20, 2, 1, 2, 3, 7, 5, 7, 3, 12, 12]
set_option maxHeartbeats 2000000 in
private lemma ok10 : checkChunk 1286 ch10 = true := by decide
private lemma len10 : ch10.length = 128 := by decide
private def ch11 : List ℕ := [1, 14, 8, 33, 7, 10, 4, 7, 2, 2, 11, 22, 25, 20, 11, 5, 4, 1, 4, 3, 35, 10, 1, 18, 14, 1, 7, 1, 2, 4, 9, 6, 21, 4, 3, 5, 2, 13, 15, 9, 3, 2, 7, 3, 5, 31, 28, 1, 8, 6, 19, 1, 5, 1, 2, 2, 11, 4, 5, 10, 3, 10, 1, 13, 4, 3, 14, 27, 2, 10, 11, 11, 1, 1, 6, 2, 3, 11, 2, 44, 55, 1, 35, 12, 8, 3, 35, 2, 1, 6, 20, 27, 12, 10, 1, 5, 4, 5, 13, 1, 6, 11, 33, 17, 3, 1, 13, 25, 7, 6, 8, 9, 3, 2, 5, 7, 4, 8, 6, 6, 23, 1, 2, 4, 3, 2, 5, 1]
set_option maxHeartbeats 2000000 in
private lemma ok11 : checkChunk 1414 ch11 = true := by decide
private lemma len11 : ch11.length = 128 := by decide
private def ch12 : List ℕ := [4, 2, 1, 12, 1, 9, 17, 20, 8, 6, 12, 8, 21, 17, 1, 2, 2, 3, 12, 20, 6, 2, 7, 1, 25, 26, 2, 8, 18, 11, 3, 6, 5, 1, 10, 10, 5, 7, 8, 8, 1, 2, 19, 6, 20, 2, 8, 11, 12, 4, 3, 5, 4, 6, 3, 9, 7, 4, 5, 9, 55, 2, 13, 23, 21, 14, 1, 2, 3, 3, 22, 13, 8, 7, 1, 2, 1, 3, 2, 16, 1, 14, 10, 3, 3, 5, 12, 6, 5, 1, 26, 2, 13, 11, 3, 4, 12, 3, 16, 14, 1, 20, 9, 6, 7, 7, 1, 10, 7, 4, 10, 9, 1, 8, 6, 5, 4, 7, 11, 9, 7, 11, 3, 17, 4, 13, 8, 16]
set_option maxHeartbeats 2000000 in
private lemma ok12 : checkChunk 1542 ch12 = true := by decide
private lemma len12 : ch12.length = 128 := by decide
private def ch13 : List ℕ := [1, 6, 4, 22, 4, 50, 31, 4, 44, 3, 2, 4, 5, 18, 32, 6, 1, 18, 1, 37, 8, 27, 4, 4, 15, 53, 5, 38, 7, 8, 26, 36, 9, 6, 29, 2, 21, 1, 8, 7, 20, 13, 1, 16, 3, 5, 15, 8, 2, 2, 1, 2, 20, 3, 1, 22, 3, 6, 1, 5, 1, 25, 13, 1, 5, 3, 22, 15, 12, 9, 2, 9, 20, 3, 3, 4, 1, 22, 5, 6, 2, 23, 3, 17, 1, 11, 1, 11, 11, 8, 8, 2, 3, 11, 11, 1, 5, 17, 3, 6, 12, 4, 14, 13, 14, 4, 2, 2, 1, 3, 44, 10, 9, 17, 9, 16, 11, 8, 15, 6, 12, 1, 10, 5, 3, 5, 4, 3]
set_option maxHeartbeats 2000000 in
private lemma ok13 : checkChunk 1670 ch13 = true := by decide
private lemma len13 : ch13.length = 128 := by decide
private def ch14 : List ℕ := [2, 5, 19, 4, 1, 79, 1, 7, 3, 16, 1, 3, 1, 12, 25, 2, 10, 9, 32, 6, 30, 1, 11, 6, 12, 4, 8, 3, 10, 5, 5, 21, 1, 1, 3, 2, 10, 9, 30, 21, 12, 4, 4, 7, 18, 5, 14, 10, 7, 13, 1, 5, 22, 2, 6, 15, 1, 3, 9, 4, 1, 10, 1, 2, 2, 10, 6, 14, 61, 16, 1, 2, 6, 4, 6, 12, 1, 18, 3, 13, 3, 4, 16, 16, 7, 2, 8, 38, 2, 7, 6, 1, 25, 11, 8, 11, 4, 6, 11, 12, 9, 15, 7, 9, 5, 10, 2, 2, 5, 6, 6, 20, 2, 1, 11, 2, 1, 9, 2, 6, 13, 24, 1, 23, 4, 30, 3, 4]
set_option maxHeartbeats 2000000 in
private lemma ok14 : checkChunk 1798 ch14 = true := by decide
private lemma len14 : ch14.length = 128 := by decide
private def ch15 : List ℕ := [11, 11, 1, 25, 4, 2, 9, 4, 3, 9, 11, 17, 3, 5, 34, 7, 1, 14, 1, 12, 8, 3, 1, 4, 7, 2, 7, 9, 1, 10, 11, 7, 2, 5, 2, 8, 3, 24, 7, 8, 14, 4, 19, 5, 1, 19, 1, 2, 4, 1, 7, 25, 6, 6, 7, 6, 1, 4, 2, 2, 41, 1, 13, 5, 5, 24, 14, 9, 32, 14, 1, 7, 12, 7, 4]
set_option maxHeartbeats 2000000 in
private lemma ok15 : checkChunk 1926 ch15 = true := by decide
private lemma len15 : ch15.length = 75 := by decide

lemma solve_all {n : ℕ} (h5 : 5 < n) (h2000 : n ≤ 2000) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (k * n + Nat.primeCounting (k * n)).Prime := by
  have hq : (n - 6) / 128 < 16 := by omega
  generalize hk : (n - 6) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 6 ch0 ok0 (n - 6) (by rw [len0]; omega) (by omega)
  · exact solve_chunk 134 ch1 ok1 (n - 134) (by rw [len1]; omega) (by omega)
  · exact solve_chunk 262 ch2 ok2 (n - 262) (by rw [len2]; omega) (by omega)
  · exact solve_chunk 390 ch3 ok3 (n - 390) (by rw [len3]; omega) (by omega)
  · exact solve_chunk 518 ch4 ok4 (n - 518) (by rw [len4]; omega) (by omega)
  · exact solve_chunk 646 ch5 ok5 (n - 646) (by rw [len5]; omega) (by omega)
  · exact solve_chunk 774 ch6 ok6 (n - 774) (by rw [len6]; omega) (by omega)
  · exact solve_chunk 902 ch7 ok7 (n - 902) (by rw [len7]; omega) (by omega)
  · exact solve_chunk 1030 ch8 ok8 (n - 1030) (by rw [len8]; omega) (by omega)
  · exact solve_chunk 1158 ch9 ok9 (n - 1158) (by rw [len9]; omega) (by omega)
  · exact solve_chunk 1286 ch10 ok10 (n - 1286) (by rw [len10]; omega) (by omega)
  · exact solve_chunk 1414 ch11 ok11 (n - 1414) (by rw [len11]; omega) (by omega)
  · exact solve_chunk 1542 ch12 ok12 (n - 1542) (by rw [len12]; omega) (by omega)
  · exact solve_chunk 1670 ch13 ok13 (n - 1670) (by rw [len13]; omega) (by omega)
  · exact solve_chunk 1798 ch14 ok14 (n - 1798) (by rw [len14]; omega) (by omega)
  · exact solve_chunk 1926 ch15 ok15 (n - 1926) (by rw [len15]; omega) (by omega)

end OeisA237712R1H1

theorem OMA.solution : OMA.R_oeis_a237712_R1.H1 := fun _ h5 h2000 =>
  OeisA237712R1H1.solve_all h5 h2000
