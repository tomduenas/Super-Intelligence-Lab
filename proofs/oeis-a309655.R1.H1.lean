import OMAReductions.R_oeis_a309655_R1

namespace OeisA309655R1H1

set_option maxRecDepth 8000

private def sp109 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private def isPrime12000 (n : ℕ) : Bool :=
  2 ≤ n && sp109.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime12000_iff {n : ℕ} (hn : n ≤ 12000) :
    isPrime12000 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime12000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hle : n.minFac ≤ 109 := by nlinarith
    have hmem : n.minFac ∈ sp109 := by
      have hall : ∀ q ∈ Finset.range 110, q.Prime → q ∈ sp109 := by decide
      exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
    rcases h.2 n.minFac hmem with hnot | hmod
    · exact hnot hsq
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isPrime12000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne]
    refine ⟨hp.two_le, fun p hpmem => ?_⟩
    have hpp : p.Prime := by
      have hall : ∀ q ∈ sp109, q.Prime := by decide
      exact hall p hpmem
    by_cases hsq : p * p ≤ n
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have heq : p = n := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hdvd
      have h2 : 2 ≤ p := hpp.two_le
      nlinarith
    · exact Or.inl hsq

private lemma S_count_succ (x : ℕ) :
    OMA.S_oeis_a309655.S (Nat.count Nat.Prime (x + 1)) =
    OMA.S_oeis_a309655.S (Nat.count Nat.Prime x) + if x.Prime then x else 0 := by
  rw [Nat.count_succ]
  split_ifs with hx
  · simp only [OMA.S_oeis_a309655.S, Finset.sum_range_succ, Nat.nth_count hx]
  · simp

private def checkBlock : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, L => L.isEmpty
  | steps + 1, x, c, s, L =>
      if isPrime12000 x then
        match L with
        | [] => false
        | s' :: rest => (s' == s + x) && checkBlock steps (x + 1) (c + 1) (s + x) rest
      else
        checkBlock steps (x + 1) c s L

private lemma checkBlock_spec :
    ∀ steps x c s (L : List ℕ),
      x + steps ≤ 12000 →
      c = Nat.count Nat.Prime x →
      s = OMA.S_oeis_a309655.S c →
      checkBlock steps x c s L = true →
      c + L.length = Nat.count Nat.Prime (x + steps) ∧
      (∀ i (hi : i < L.length), L[i] = OMA.S_oeis_a309655.S (c + 1 + i))
  | 0, x, c, _, L, _, hc, _, hok => by
      simp only [checkBlock, List.isEmpty_iff] at hok
      subst hok
      exact ⟨by simpa using hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | steps + 1, x, c, s, L, hle, hc, hs, hok => by
      simp only [checkBlock] at hok
      split_ifs at hok with hp
      · have hxp : x.Prime := (isPrime12000_iff (by omega)).mp hp
        cases L with
        | nil => simp at hok
        | cons s' rest =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            have hc1 : c + 1 = Nat.count Nat.Prime (x + 1) := by
              rw [Nat.count_succ, if_pos hxp, hc]
            have hs1 : s + x = OMA.S_oeis_a309655.S (c + 1) := by
              rw [hc1, S_count_succ, if_pos hxp, ← hc, ← hs]
            have ih := checkBlock_spec steps (x + 1) (c + 1) (s + x) rest (by omega) hc1 hs1 hok.2
            refine ⟨?_, ?_⟩
            · have : x + 1 + steps = x + (steps + 1) := by omega
              rw [← this, ← ih.1]; simp; omega
            · intro i hi
              cases i with
              | zero => simpa [hok.1] using hs1
              | succ i' =>
                  have := ih.2 i' (by simpa using hi)
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      · have hxnp : ¬ x.Prime := fun h => hp ((isPrime12000_iff (by omega)).mpr h)
        have hc1 : c = Nat.count Nat.Prime (x + 1) := by
          rw [Nat.count_succ, if_neg hxnp, hc]; simp
        have ih := checkBlock_spec steps (x + 1) c s L (by omega) hc1 hs hok
        have : x + 1 + steps = x + (steps + 1) := by omega
        exact ⟨by rw [← this]; exact ih.1, ih.2⟩

private lemma S_strictMono : StrictMono OMA.S_oeis_a309655.S := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [OMA.S_oeis_a309655.S, Finset.sum_range_succ]
  have hp : (Nat.nth Nat.Prime k).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hpos := hp.pos
  omega

private lemma F_add_S (n m : ℕ) :
    OMA.S_oeis_a309655.F n m + OMA.S_oeis_a309655.S n = OMA.S_oeis_a309655.S (n + m) := by
  simp only [OMA.S_oeis_a309655.F, OMA.S_oeis_a309655.S]
  rw [add_comm, Finset.sum_range_add]

private lemma a_eq_zero_iff (n : ℕ) :
    OMA.S_oeis_a309655.a n = 0 ↔ ∃ m : ℕ, OMA.S_oeis_a309655.S (n + m) = 2 * OMA.S_oeis_a309655.S n := by
  unfold OMA.S_oeis_a309655.a
  have hne : {d : ℕ | ∃ m : ℕ, OMA.S_oeis_a309655.F n m + d = OMA.S_oeis_a309655.S n}.Nonempty :=
    ⟨OMA.S_oeis_a309655.S n, 0, by simp [OMA.S_oeis_a309655.F]⟩
  constructor
  · intro h
    have h0 : 0 ∈ {d : ℕ | ∃ m : ℕ, OMA.S_oeis_a309655.F n m + d = OMA.S_oeis_a309655.S n} := by
      rw [← h]; exact Nat.sInf_mem hne
    obtain ⟨m, hm⟩ := h0
    refine ⟨m, ?_⟩
    have := F_add_S n m
    omega
  · rintro ⟨m, hm⟩
    have h0 : 0 ∈ {d : ℕ | ∃ m : ℕ, OMA.S_oeis_a309655.F n m + d = OMA.S_oeis_a309655.S n} := by
      refine ⟨m, ?_⟩
      have := F_add_S n m
      omega
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

private def blk0 : List ℕ := [2, 5, 10, 17, 28, 41, 58, 77, 100, 129, 160, 197, 238, 281, 328, 381, 440, 501, 568, 639, 712, 791, 874, 963, 1060, 1161, 1264, 1371, 1480, 1593, 1720, 1851, 1988, 2127, 2276, 2427, 2584, 2747, 2914, 3087, 3266, 3447, 3638, 3831, 4028, 4227, 4438, 4661, 4888, 5117, 5350, 5589, 5830, 6081, 6338, 6601, 6870, 7141, 7418, 7699, 7982, 8275, 8582, 8893, 9206, 9523, 9854, 10191, 10538, 10887, 11240, 11599, 11966, 12339, 12718, 13101, 13490, 13887, 14288, 14697, 15116, 15537, 15968, 16401, 16840, 17283, 17732, 18189, 18650, 19113, 19580, 20059, 20546, 21037, 21536, 22039, 22548, 23069, 23592, 24133, 24680, 25237, 25800, 26369, 26940, 27517, 28104, 28697, 29296, 29897, 30504, 31117, 31734, 32353, 32984, 33625, 34268, 34915, 35568, 36227, 36888, 37561, 38238, 38921, 39612, 40313, 41022, 41741, 42468, 43201, 43940, 44683, 45434, 46191, 46952, 47721, 48494, 49281, 50078, 50887, 51698, 52519, 53342, 54169, 54998, 55837, 56690, 57547, 58406, 59269, 60146, 61027, 61910, 62797, 63704, 64615, 65534, 66463, 67400, 68341, 69288, 70241, 71208, 72179, 73156, 74139, 75130, 76127]
set_option maxHeartbeats 1000000 in
private lemma blk0_ok : checkBlock 1000 0 0 0 blk0 = true := by decide
private lemma blk0_len : blk0.length = 168 := by decide
private def blk1 : List ℕ := [77136, 78149, 79168, 80189, 81220, 82253, 83292, 84341, 85392, 86453, 87516, 88585, 89672, 90763, 91856, 92953, 94056, 95165, 96282, 97405, 98534, 99685, 100838, 102001, 103172, 104353, 105540, 106733, 107934, 109147, 110364, 111587, 112816, 114047, 115284, 116533, 117792, 119069, 120348, 121631, 122920, 124211, 125508, 126809, 128112, 129419, 130738, 132059, 133386, 134747, 136114, 137487, 138868, 140267, 141676, 143099, 144526, 145955, 147388, 148827, 150274, 151725, 153178, 154637, 156108, 157589, 159072, 160559, 162048, 163541, 165040, 166551, 168074, 169605, 171148, 172697, 174250, 175809, 177376, 178947, 180526, 182109, 183706, 185307, 186914, 188523, 190136, 191755, 193376, 195003, 196640, 198297, 199960, 201627, 203296, 204989, 206686, 208385, 210094, 211815, 213538, 215271, 217012, 218759, 220512, 222271, 224048, 225831, 227618, 229407, 231208, 233019, 234842, 236673, 238520, 240381, 242248, 244119, 245992, 247869, 249748, 251637, 253538, 255445, 257358, 259289, 261222, 263171, 265122, 267095, 269074, 271061, 273054, 275051, 277050]
set_option maxHeartbeats 1000000 in
private lemma blk1_ok : checkBlock 1000 1000 168 76127 blk1 = true := by decide
private lemma blk1_len : blk1.length = 135 := by decide
private def blk2 : List ℕ := [279053, 281064, 283081, 285108, 287137, 289176, 291229, 293292, 295361, 297442, 299525, 301612, 303701, 305800, 307911, 310024, 312153, 314284, 316421, 318562, 320705, 322858, 325019, 327198, 329401, 331608, 333821, 336042, 338279, 340518, 342761, 345012, 347279, 349548, 351821, 354102, 356389, 358682, 360979, 363288, 365599, 367932, 370271, 372612, 374959, 377310, 379667, 382038, 384415, 386796, 389179, 391568, 393961, 396360, 398771, 401188, 403611, 406048, 408489, 410936, 413395, 415862, 418335, 420812, 423315, 425836, 428367, 430906, 433449, 435998, 438549, 441106, 443685, 446276, 448869, 451478, 454095, 456716, 459349, 461996, 464653, 467312, 469975, 472646, 475323, 478006, 480693, 483382, 486075, 488774, 491481, 494192, 496905, 499624, 502353, 505084, 507825, 510574, 513327, 516094, 518871, 521660, 524451, 527248, 530049, 532852, 535671, 538504, 541341, 544184, 547035, 549892, 552753, 555632, 558519, 561416, 564319, 567228, 570145, 573072, 576011, 578964, 581921, 584884, 587853, 590824, 593823]
set_option maxHeartbeats 1000000 in
private lemma blk2_ok : checkBlock 1000 2000 303 277050 blk2 = true := by decide
private lemma blk2_len : blk2.length = 127 := by decide
private def blk3 : List ℕ := [596824, 599835, 602854, 605877, 608914, 611955, 615004, 618065, 621132, 624211, 627294, 630383, 633492, 636611, 639732, 642869, 646032, 649199, 652368, 655549, 658736, 661927, 665130, 668339, 671556, 674777, 678006, 681257, 684510, 687767, 691026, 694297, 697596, 700897, 704204, 707517, 710836, 714159, 717488, 720819, 724162, 727509, 730868, 734229, 737600, 740973, 744362, 747753, 751160, 754573, 758006, 761455, 764912, 768373, 771836, 775303, 778772, 782263, 785762, 789273, 792790, 796317, 799846, 803379, 806918, 810459, 814006, 817563, 821122, 824693, 828274, 831857, 835450, 839057, 842670, 846287, 849910, 853541, 857178, 860821, 864480, 868151, 871824, 875501, 879192, 882889, 886590, 890299, 894018, 897745, 901478, 905217, 908978, 912745, 916514, 920293, 924086, 927883, 931686, 935507, 939330, 943163, 947010, 950861, 954714, 958577, 962454, 966335, 970224, 974131, 978042, 981959, 985878, 989801, 993730, 997661, 1001604, 1005551, 1009518, 1013507]
set_option maxHeartbeats 1000000 in
private lemma blk3_ok : checkBlock 1000 3000 430 593823 blk3 = true := by decide
private lemma blk3_len : blk3.length = 120 := by decide
private def blk4 : List ℕ := [1017508, 1021511, 1025518, 1029531, 1033550, 1037571, 1041598, 1045647, 1049698, 1053755, 1057828, 1061907, 1065998, 1070091, 1074190, 1078301, 1082428, 1086557, 1090690, 1094829, 1098982, 1103139, 1107298, 1111475, 1115676, 1119887, 1124104, 1128323, 1132552, 1136783, 1141024, 1145267, 1149520, 1153779, 1158040, 1162311, 1166584, 1170867, 1175156, 1179453, 1183780, 1188117, 1192456, 1196805, 1201162, 1205525, 1209898, 1214289, 1218686, 1223095, 1227516, 1231939, 1236380, 1240827, 1245278, 1249735, 1254198, 1258679, 1263162, 1267655, 1272162, 1276675, 1281192, 1285711, 1290234, 1294781, 1299330, 1303891, 1308458, 1313041, 1317632, 1322229, 1326832, 1331453, 1336090, 1340729, 1345372, 1350021, 1354672, 1359329, 1363992, 1368665, 1373344, 1378035, 1382738, 1387459, 1392182, 1396911, 1401644, 1406395, 1411154, 1415937, 1420724, 1425513, 1430306, 1435105, 1439906, 1444719, 1449536, 1454367, 1459228, 1464099, 1468976, 1473865, 1478768, 1483677, 1488596, 1493527, 1498460, 1503397, 1508340, 1513291, 1518248, 1523215, 1528184, 1533157, 1538144, 1543137, 1548136]
set_option maxHeartbeats 1000000 in
private lemma blk4_ok : checkBlock 1000 4000 550 1013507 blk4 = true := by decide
private lemma blk4_len : blk4.length = 119 := by decide
private def blk5 : List ℕ := [1553139, 1558148, 1563159, 1568180, 1573203, 1578242, 1583293, 1588352, 1593429, 1598510, 1603597, 1608696, 1613797, 1618904, 1624017, 1629136, 1634283, 1639436, 1644603, 1649774, 1654953, 1660142, 1665339, 1670548, 1675775, 1681006, 1686239, 1691476, 1696737, 1702010, 1707289, 1712570, 1717867, 1723170, 1728479, 1733802, 1739135, 1744482, 1749833, 1755214, 1760601, 1765994, 1771393, 1776800, 1782213, 1787630, 1793049, 1798480, 1803917, 1809358, 1814801, 1820250, 1825721, 1831198, 1836677, 1842160, 1847661, 1853164, 1858671, 1864190, 1869711, 1875238, 1880769, 1886326, 1891889, 1897458, 1903031, 1908612, 1914203, 1919826, 1925465, 1931106, 1936753, 1942404, 1948057, 1953714, 1959373, 1965042, 1970725, 1976414, 1982107, 1987808, 1993519, 1999236, 2004973, 2010714, 2016457, 2022206, 2027985, 2033768, 2039559, 2045360, 2051167, 2056980, 2062801, 2068628, 2074467, 2080310, 2086159, 2092010, 2097867, 2103728, 2109595, 2115464, 2121343, 2127224, 2133121, 2139024, 2144947, 2150874, 2156813, 2162766, 2168747, 2174734]
set_option maxHeartbeats 1000000 in
private lemma blk5_ok : checkBlock 1000 5000 669 1548136 blk5 = true := by decide
private lemma blk5_len : blk5.length = 114 := by decide
private def blk6 : List ℕ := [2180741, 2186752, 2192781, 2198818, 2204861, 2210908, 2216961, 2223028, 2229101, 2235180, 2241269, 2247360, 2253461, 2259574, 2265695, 2271826, 2277959, 2284102, 2290253, 2296416, 2302589, 2308786, 2314985, 2321188, 2327399, 2333616, 2339837, 2346066, 2352313, 2358570, 2364833, 2371102, 2377373, 2383650, 2389937, 2396236, 2402537, 2408848, 2415165, 2421488, 2427817, 2434154, 2440497, 2446850, 2453209, 2459570, 2465937, 2472310, 2478689, 2485078, 2491475, 2497896, 2504323, 2510772, 2517223, 2523692, 2530165, 2536646, 2543137, 2549658, 2556187, 2562734, 2569285, 2575838, 2582401, 2588970, 2595541, 2602118, 2608699, 2615298, 2621905, 2628524, 2635161, 2641814, 2648473, 2655134, 2661807, 2668486, 2675175, 2681866, 2688567, 2695270, 2701979, 2708698, 2715431, 2722168, 2728929, 2735692, 2742471, 2749252, 2756043, 2762836, 2769639, 2776462, 2783289, 2790118, 2796951, 2803792, 2810649, 2817512, 2824381, 2831252, 2838135, 2845034, 2851941, 2858852, 2865769, 2872716, 2879665, 2886624, 2893585, 2900552, 2907523, 2914500, 2921483, 2928474, 2935471]
set_option maxHeartbeats 1000000 in
private lemma blk6_ok : checkBlock 1000 6000 783 2174734 blk6 = true := by decide
private lemma blk6_len : blk6.length = 117 := by decide
private def blk7 : List ℕ := [2942472, 2949485, 2956504, 2963531, 2970570, 2977613, 2984670, 2991739, 2998818, 3005921, 3013030, 3020151, 3027278, 3034407, 3041558, 3048717, 3055894, 3063081, 3070274, 3077481, 3084692, 3091905, 3099124, 3106353, 3113590, 3120833, 3128080, 3135333, 3142616, 3149913, 3157220, 3164529, 3171850, 3179181, 3186514, 3193863, 3201214, 3208583, 3215976, 3223387, 3230804, 3238237, 3245688, 3253145, 3260604, 3268081, 3275562, 3283049, 3290538, 3298037, 3305544, 3313061, 3320584, 3328113, 3335650, 3343191, 3350738, 3358287, 3365846, 3373407, 3380980, 3388557, 3396140, 3403729, 3411320, 3418923, 3426530, 3434151, 3441790, 3449433, 3457082, 3464751, 3472424, 3480105, 3487792, 3495483, 3503182, 3510885, 3518602, 3526325, 3534052, 3541793, 3549546, 3557303, 3565062, 3572851, 3580644, 3588461, 3596284, 3604113, 3611954, 3619807, 3627674, 3635547, 3643424, 3651303, 3659186, 3667087, 3674994, 3682913, 3690840, 3698773, 3706710, 3714659, 3722610, 3730573, 3738566]
set_option maxHeartbeats 1000000 in
private lemma blk7_ok : checkBlock 1000 7000 900 2935471 blk7 = true := by decide
private lemma blk7_len : blk7.length = 107 := by decide
private def blk8 : List ℕ := [3746575, 3754586, 3762603, 3770642, 3778695, 3786754, 3794823, 3802904, 3810991, 3819080, 3827173, 3835274, 3843385, 3851502, 3859625, 3867772, 3875933, 3884100, 3892271, 3900450, 3908641, 3916850, 3925069, 3933290, 3941521, 3949754, 3957991, 3966234, 3974497, 3982766, 3991039, 3999326, 4007617, 4015910, 4024207, 4032518, 4040835, 4049164, 4057517, 4065880, 4074249, 4082626, 4091013, 4099402, 4107821, 4116244, 4124673, 4133104, 4141547, 4149994, 4158455, 4166922, 4175423, 4183936, 4192457, 4200984, 4209521, 4218060, 4226603, 4235166, 4243739, 4252320, 4260917, 4269516, 4278125, 4286748, 4295375, 4304004, 4312645, 4321292, 4329955, 4338624, 4347301, 4355982, 4364671, 4373364, 4382063, 4390770, 4399483, 4408202, 4416933, 4425670, 4434411, 4443158, 4451911, 4460672, 4469451, 4478234, 4487037, 4495844, 4504663, 4513484, 4522315, 4531152, 4539991, 4548840, 4557701, 4566564, 4575431, 4584318, 4593211, 4602134, 4611063, 4619996, 4628937, 4637888, 4646851, 4655820, 4664791, 4673790]
set_option maxHeartbeats 1000000 in
private lemma blk8_ok : checkBlock 1000 8000 1007 3738566 blk8 = true := by decide
private lemma blk8_len : blk8.length = 110 := by decide
private def blk9 : List ℕ := [4682791, 4691798, 4700809, 4709822, 4718851, 4727892, 4736935, 4745984, 4755043, 4764110, 4773201, 4782304, 4791413, 4800540, 4809673, 4818810, 4827961, 4837118, 4846279, 4855452, 4864633, 4873820, 4883019, 4892222, 4901431, 4910652, 4919879, 4929118, 4938359, 4947616, 4956893, 4966174, 4975457, 4984750, 4994061, 5003380, 5012703, 5022040, 5031381, 5040724, 5050073, 5059444, 5068821, 5078212, 5087609, 5097012, 5106425, 5115844, 5125265, 5134696, 5144129, 5153566, 5163005, 5172466, 5181929, 5191396, 5200869, 5210348, 5219839, 5229336, 5238847, 5248368, 5257901, 5267440, 5276987, 5286538, 5296125, 5305726, 5315339, 5324958, 5334581, 5344210, 5353841, 5363484, 5373133, 5382794, 5392471, 5402150, 5411839, 5421536, 5431255, 5440976, 5450709, 5460448, 5470191, 5479940, 5489707, 5499476, 5509257, 5519044, 5528835, 5538638, 5548449, 5558266, 5568095, 5577928, 5587767, 5597618, 5607475, 5617334, 5627205, 5637088, 5646975, 5656876, 5666783, 5676706, 5686635, 5696566, 5706507, 5716456, 5726423, 5736396]
set_option maxHeartbeats 1000000 in
private lemma blk9_ok : checkBlock 1000 9000 1117 4673790 blk9 = true := by decide
private lemma blk9_len : blk9.length = 112 := by decide
private def blk10 : List ℕ := [5746403, 5756412, 5766449, 5776488, 5786549, 5796616, 5806685, 5816764, 5826855, 5836948, 5847047, 5857150, 5867261, 5877394, 5887533, 5897674, 5907825, 5917984, 5928147, 5938316, 5948493, 5958674, 5968867, 5979078, 5989301, 5999544, 6009791, 6020044, 6030303, 6040570, 6050841, 6061114, 6071403, 6081704, 6092007, 6102320, 6112641, 6122972, 6133305, 6143642, 6153985, 6164342, 6174711, 6185102, 6195501, 6205928, 6216357, 6226790, 6237243, 6247700, 6258159, 6268622, 6279099, 6289586, 6300085, 6310586, 6321099, 6331628, 6342159, 6352718, 6363285, 6373874, 6384471, 6395072, 6405679, 6416292, 6426919, 6437550, 6448189, 6458840, 6469497, 6480160, 6490827, 6501514, 6512205, 6522914, 6533625, 6544348, 6555077, 6565810, 6576549, 6587302, 6598073, 6608854, 6619643, 6630442, 6641273, 6652110, 6662957, 6673810, 6684669, 6695530, 6706397, 6717280, 6728169, 6739060, 6749963, 6760872, 6771809, 6782748, 6793697, 6804654, 6815627, 6826606, 6837593, 6848586]
set_option maxHeartbeats 1000000 in
private lemma blk10_ok : checkBlock 1000 10000 1229 5736396 blk10 = true := by decide
private lemma blk10_len : blk10.length = 106 := by decide
private def blk11 : List ℕ := [6859589, 6870616, 6881663, 6892720, 6903779, 6914848, 6925919, 6937002, 6948089, 6959182, 6970295, 6981412, 6992531, 7003662, 7014811, 7025970, 7037131, 7048302, 7059475, 7070652, 7081849, 7093062, 7104301, 7115544, 7126795, 7138052, 7149313, 7160586, 7171865, 7183152, 7194451, 7205762, 7217079, 7228400, 7239729, 7251080, 7262433, 7273802, 7285185, 7296578, 7307977, 7319388, 7330811, 7342248, 7353691, 7365138, 7376605, 7388076, 7399559, 7411048, 7422539, 7434036, 7445539, 7457058, 7468585, 7480134, 7491685, 7503264, 7514851, 7526444, 7538041, 7549658, 7561279, 7572912, 7584569, 7596246, 7607927, 7619616, 7631315, 7643016, 7654733, 7666452, 7678183, 7689926, 7701703, 7713482, 7725265, 7737054, 7748855, 7760662, 7772475, 7784296, 7796123, 7807954, 7819787, 7831626, 7843489, 7855356, 7867243, 7879140, 7891043, 7902952, 7914875, 7926802, 7938735, 7950674, 7962615, 7974568, 7986527, 7998496, 8010467, 8022448, 8034435]
set_option maxHeartbeats 1000000 in
private lemma blk11_ok : checkBlock 1000 11000 1335 6848586 blk11 = true := by decide
private lemma blk11_len : blk11.length = 103 := by decide

private def pref : List ℕ :=
  0 :: (blk0 ++ (blk1 ++ (blk2 ++ (blk3 ++ (blk4 ++ (blk5 ++ (blk6 ++ (blk7 ++ (blk8 ++ (blk9 ++ (blk10 ++ (blk11))))))))))))
private lemma pref_len : pref.length = 1439 := by decide

private lemma getElem_append_eq {α : Type*} (A B : List α) (k : ℕ) (hk : k < (A ++ B).length) :
    (A ++ B)[k] = if h : k < A.length then A[k] else B[k - A.length]'(by simp at hk; omega) := by
  split_ifs with h
  · exact List.getElem_append_left h
  · exact List.getElem_append_right (by omega)

private lemma pref_sound : ∀ k (hk : k < pref.length), pref[k] = OMA.S_oeis_a309655.S k := by
  have hc0 : (0 : ℕ) = Nat.count Nat.Prime 0 := by simp
  have hs0 : (0 : ℕ) = OMA.S_oeis_a309655.S 0 := by simp [OMA.S_oeis_a309655.S]
  have h0 := checkBlock_spec 1000 0 0 0 blk0 (by omega) hc0 hs0 blk0_ok
  have hc1 : (168 : ℕ) = Nat.count Nat.Prime 1000 := by
    have := h0.1; rw [blk0_len] at this; simpa using this
  have hs1 : (76127 : ℕ) = OMA.S_oeis_a309655.S 168 := by
    have := h0.2 167 (by rw [blk0_len]; omega)
    have hv : blk0[167]'(by rw [blk0_len]; omega) = 76127 := by decide
    rw [hv] at this; simpa using this
  have h1 := checkBlock_spec 1000 1000 168 76127 blk1 (by omega) hc1 hs1 blk1_ok
  have hc2 : (303 : ℕ) = Nat.count Nat.Prime 2000 := by
    have := h1.1; rw [blk1_len] at this; simpa using this
  have hs2 : (277050 : ℕ) = OMA.S_oeis_a309655.S 303 := by
    have := h1.2 134 (by rw [blk1_len]; omega)
    have hv : blk1[134]'(by rw [blk1_len]; omega) = 277050 := by decide
    rw [hv] at this; simpa using this
  have h2 := checkBlock_spec 1000 2000 303 277050 blk2 (by omega) hc2 hs2 blk2_ok
  have hc3 : (430 : ℕ) = Nat.count Nat.Prime 3000 := by
    have := h2.1; rw [blk2_len] at this; simpa using this
  have hs3 : (593823 : ℕ) = OMA.S_oeis_a309655.S 430 := by
    have := h2.2 126 (by rw [blk2_len]; omega)
    have hv : blk2[126]'(by rw [blk2_len]; omega) = 593823 := by decide
    rw [hv] at this; simpa using this
  have h3 := checkBlock_spec 1000 3000 430 593823 blk3 (by omega) hc3 hs3 blk3_ok
  have hc4 : (550 : ℕ) = Nat.count Nat.Prime 4000 := by
    have := h3.1; rw [blk3_len] at this; simpa using this
  have hs4 : (1013507 : ℕ) = OMA.S_oeis_a309655.S 550 := by
    have := h3.2 119 (by rw [blk3_len]; omega)
    have hv : blk3[119]'(by rw [blk3_len]; omega) = 1013507 := by decide
    rw [hv] at this; simpa using this
  have h4 := checkBlock_spec 1000 4000 550 1013507 blk4 (by omega) hc4 hs4 blk4_ok
  have hc5 : (669 : ℕ) = Nat.count Nat.Prime 5000 := by
    have := h4.1; rw [blk4_len] at this; simpa using this
  have hs5 : (1548136 : ℕ) = OMA.S_oeis_a309655.S 669 := by
    have := h4.2 118 (by rw [blk4_len]; omega)
    have hv : blk4[118]'(by rw [blk4_len]; omega) = 1548136 := by decide
    rw [hv] at this; simpa using this
  have h5 := checkBlock_spec 1000 5000 669 1548136 blk5 (by omega) hc5 hs5 blk5_ok
  have hc6 : (783 : ℕ) = Nat.count Nat.Prime 6000 := by
    have := h5.1; rw [blk5_len] at this; simpa using this
  have hs6 : (2174734 : ℕ) = OMA.S_oeis_a309655.S 783 := by
    have := h5.2 113 (by rw [blk5_len]; omega)
    have hv : blk5[113]'(by rw [blk5_len]; omega) = 2174734 := by decide
    rw [hv] at this; simpa using this
  have h6 := checkBlock_spec 1000 6000 783 2174734 blk6 (by omega) hc6 hs6 blk6_ok
  have hc7 : (900 : ℕ) = Nat.count Nat.Prime 7000 := by
    have := h6.1; rw [blk6_len] at this; simpa using this
  have hs7 : (2935471 : ℕ) = OMA.S_oeis_a309655.S 900 := by
    have := h6.2 116 (by rw [blk6_len]; omega)
    have hv : blk6[116]'(by rw [blk6_len]; omega) = 2935471 := by decide
    rw [hv] at this; simpa using this
  have h7 := checkBlock_spec 1000 7000 900 2935471 blk7 (by omega) hc7 hs7 blk7_ok
  have hc8 : (1007 : ℕ) = Nat.count Nat.Prime 8000 := by
    have := h7.1; rw [blk7_len] at this; simpa using this
  have hs8 : (3738566 : ℕ) = OMA.S_oeis_a309655.S 1007 := by
    have := h7.2 106 (by rw [blk7_len]; omega)
    have hv : blk7[106]'(by rw [blk7_len]; omega) = 3738566 := by decide
    rw [hv] at this; simpa using this
  have h8 := checkBlock_spec 1000 8000 1007 3738566 blk8 (by omega) hc8 hs8 blk8_ok
  have hc9 : (1117 : ℕ) = Nat.count Nat.Prime 9000 := by
    have := h8.1; rw [blk8_len] at this; simpa using this
  have hs9 : (4673790 : ℕ) = OMA.S_oeis_a309655.S 1117 := by
    have := h8.2 109 (by rw [blk8_len]; omega)
    have hv : blk8[109]'(by rw [blk8_len]; omega) = 4673790 := by decide
    rw [hv] at this; simpa using this
  have h9 := checkBlock_spec 1000 9000 1117 4673790 blk9 (by omega) hc9 hs9 blk9_ok
  have hc10 : (1229 : ℕ) = Nat.count Nat.Prime 10000 := by
    have := h9.1; rw [blk9_len] at this; simpa using this
  have hs10 : (5736396 : ℕ) = OMA.S_oeis_a309655.S 1229 := by
    have := h9.2 111 (by rw [blk9_len]; omega)
    have hv : blk9[111]'(by rw [blk9_len]; omega) = 5736396 := by decide
    rw [hv] at this; simpa using this
  have h10 := checkBlock_spec 1000 10000 1229 5736396 blk10 (by omega) hc10 hs10 blk10_ok
  have hc11 : (1335 : ℕ) = Nat.count Nat.Prime 11000 := by
    have := h10.1; rw [blk10_len] at this; simpa using this
  have hs11 : (6848586 : ℕ) = OMA.S_oeis_a309655.S 1335 := by
    have := h10.2 105 (by rw [blk10_len]; omega)
    have hv : blk10[105]'(by rw [blk10_len]; omega) = 6848586 := by decide
    rw [hv] at this; simpa using this
  have h11 := checkBlock_spec 1000 11000 1335 6848586 blk11 (by omega) hc11 hs11 blk11_ok
  have htail : ∀ (k' : ℕ) (hk' : k' < (blk0 ++ (blk1 ++ (blk2 ++ (blk3 ++ (blk4 ++ (blk5 ++ (blk6 ++ (blk7 ++ (blk8 ++ (blk9 ++ (blk10 ++ (blk11)))))))))))).length),
      (blk0 ++ (blk1 ++ (blk2 ++ (blk3 ++ (blk4 ++ (blk5 ++ (blk6 ++ (blk7 ++ (blk8 ++ (blk9 ++ (blk10 ++ (blk11))))))))))))[k'] = OMA.S_oeis_a309655.S (k' + 1) := by
    intro k' hk'
    have hk'lt : k' < 1438 := by
      have hplen := pref_len
      simp only [pref, List.length_cons] at hplen
      omega
    by_cases hb0 : k' < 168
    · rw [List.getElem_append_left (by rw [blk0_len]; omega)]
      have hres := h0.2 k' (by rw [blk0_len]; omega)
      have hidx : 0 + 1 + k' = k' + 1 := by omega
      rw [hidx] at hres
      exact hres
    rw [List.getElem_append_right (by rw [blk0_len]; omega)]
    simp only [blk0_len]
    by_cases hb1 : k' < 303
    · rw [List.getElem_append_left (by rw [blk1_len]; omega)]
      have hres := h1.2 (k' - 168) (by rw [blk1_len]; omega)
      have hidx : 168 + 1 + (k' - 168) = k' + 1 := by omega
      rw [hidx] at hres
      exact hres
    rw [List.getElem_append_right (by rw [blk1_len]; omega)]
    simp only [blk1_len]
    by_cases hb2 : k' < 430
    · rw [List.getElem_append_left (by rw [blk2_len]; omega)]
      have hres := h2.2 (k' - 303) (by rw [blk2_len]; omega)
      have hidx : 303 + 1 + (k' - 303) = k' + 1 := by omega
      rw [hidx] at hres
      convert hres using 2; omega
    rw [List.getElem_append_right (by rw [blk2_len]; omega)]
    simp only [blk2_len]
    by_cases hb3 : k' < 550
    · rw [List.getElem_append_left (by rw [blk3_len]; omega)]
      have hres := h3.2 (k' - 430) (by rw [blk3_len]; omega)
      have hidx : 430 + 1 + (k' - 430) = k' + 1 := by omega
      rw [hidx] at hres
      convert hres using 2; omega
    rw [List.getElem_append_right (by rw [blk3_len]; omega)]
    simp only [blk3_len]
    by_cases hb4 : k' < 669
    · rw [List.getElem_append_left (by rw [blk4_len]; omega)]
      have hres := h4.2 (k' - 550) (by rw [blk4_len]; omega)
      have hidx : 550 + 1 + (k' - 550) = k' + 1 := by omega
      rw [hidx] at hres
      convert hres using 2; omega
    rw [List.getElem_append_right (by rw [blk4_len]; omega)]
    simp only [blk4_len]
    by_cases hb5 : k' < 783
    · rw [List.getElem_append_left (by rw [blk5_len]; omega)]
      have hres := h5.2 (k' - 669) (by rw [blk5_len]; omega)
      have hidx : 669 + 1 + (k' - 669) = k' + 1 := by omega
      rw [hidx] at hres
      convert hres using 2; omega
    rw [List.getElem_append_right (by rw [blk5_len]; omega)]
    simp only [blk5_len]
    by_cases hb6 : k' < 900
    · rw [List.getElem_append_left (by rw [blk6_len]; omega)]
      have hres := h6.2 (k' - 783) (by rw [blk6_len]; omega)
      have hidx : 783 + 1 + (k' - 783) = k' + 1 := by omega
      rw [hidx] at hres
      convert hres using 2; omega
    rw [List.getElem_append_right (by rw [blk6_len]; omega)]
    simp only [blk6_len]
    by_cases hb7 : k' < 1007
    · rw [List.getElem_append_left (by rw [blk7_len]; omega)]
      have hres := h7.2 (k' - 900) (by rw [blk7_len]; omega)
      have hidx : 900 + 1 + (k' - 900) = k' + 1 := by omega
      rw [hidx] at hres
      convert hres using 2; omega
    rw [List.getElem_append_right (by rw [blk7_len]; omega)]
    simp only [blk7_len]
    by_cases hb8 : k' < 1117
    · rw [List.getElem_append_left (by rw [blk8_len]; omega)]
      have hres := h8.2 (k' - 1007) (by rw [blk8_len]; omega)
      have hidx : 1007 + 1 + (k' - 1007) = k' + 1 := by omega
      rw [hidx] at hres
      convert hres using 2; omega
    rw [List.getElem_append_right (by rw [blk8_len]; omega)]
    simp only [blk8_len]
    by_cases hb9 : k' < 1229
    · rw [List.getElem_append_left (by rw [blk9_len]; omega)]
      have hres := h9.2 (k' - 1117) (by rw [blk9_len]; omega)
      have hidx : 1117 + 1 + (k' - 1117) = k' + 1 := by omega
      rw [hidx] at hres
      convert hres using 2; omega
    rw [List.getElem_append_right (by rw [blk9_len]; omega)]
    simp only [blk9_len]
    by_cases hb10 : k' < 1335
    · rw [List.getElem_append_left (by rw [blk10_len]; omega)]
      have hres := h10.2 (k' - 1229) (by rw [blk10_len]; omega)
      have hidx : 1229 + 1 + (k' - 1229) = k' + 1 := by omega
      rw [hidx] at hres
      convert hres using 2; omega
    rw [List.getElem_append_right (by rw [blk10_len]; omega)]
    simp only [blk10_len]
    have hres := h11.2 (k' - 1335) (by rw [blk11_len]; omega)
    have hidx : 1335 + 1 + (k' - 1335) = k' + 1 := by omega
    rw [hidx] at hres
    convert hres using 2; omega
  intro k hk
  cases k with
  | zero => simp [pref, OMA.S_oeis_a309655.S]
  | succ k' => exact htail k' (by simpa [pref] using hk)

private def checkWit (n m : ℕ) : Bool :=
  if n == 0 || n == 2 || n == 532 then
    decide (n + m < pref.length) && decide (pref[n + m]! == 2 * pref[n]!)
  else
    decide (n + m + 1 < pref.length) &&
    decide (pref[n + m]! < 2 * pref[n]!) &&
    decide (2 * pref[n]! < pref[n + m + 1]!)

private def checkWChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n0, m :: rest => checkWit n0 m && checkWChunk (n0 + 1) rest

private lemma checkWChunk_get {n0 : ℕ} :
    ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length),
      checkWChunk n0 L = true → checkWit (n0 + i) L[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by
      simp only [checkWChunk, Bool.and_eq_true] at h
      simpa using h.1
  | _ :: rest, i + 1, hi, h => by
      simp only [checkWChunk, Bool.and_eq_true] at h
      have ih := checkWChunk_get rest i (by simpa using hi) h.2
      have heq : n0 + 1 + i = n0 + (i + 1) := by omega
      simpa [heq] using ih

private lemma solve_wchunk (n0 : ℕ) (L : List ℕ) (hok : checkWChunk n0 L = true)
    (i : ℕ) (hi : i < L.length) {n : ℕ} (hn : n0 + i = n) :
    OMA.S_oeis_a309655.a n = 0 ↔ n ∈ ({0, 2, 532} : Finset ℕ) := by
  have h1 := checkWChunk_get L i hi hok
  rw [hn] at h1
  set m := L[i]
  rw [a_eq_zero_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  unfold checkWit at h1
  by_cases hmem : n = 0 ∨ n = 2 ∨ n = 532
  · have hcond : (n == 0 || n == 2 || n == 532) = true := by
      rcases hmem with rfl | rfl | rfl <;> decide
    rw [if_pos hcond] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    have hnm : n + m < pref.length := h1.1
    have hnlt : n < pref.length := by omega
    have heq : pref[n + m] = 2 * pref[n] := by
      simpa [getElem!_pos pref (n + m) hnm, getElem!_pos pref n hnlt] using h1.2
    rw [pref_sound (n + m) hnm, pref_sound n hnlt] at heq
    exact ⟨fun _ => hmem, fun _ => ⟨m, heq⟩⟩
  · have hcond : (n == 0 || n == 2 || n == 532) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨fun h => hmem (Or.inl h), fun h => hmem (Or.inr (Or.inl h))⟩,
             fun h => hmem (Or.inr (Or.inr h))⟩
    rw [if_neg (by simp [hcond])] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have hnm1 : n + m + 1 < pref.length := h1.1.1
    have hnm : n + m < pref.length := by omega
    have hnlt : n < pref.length := by omega
    have hlt1 : pref[n + m] < 2 * pref[n] := by
      simpa [getElem!_pos pref (n + m) hnm, getElem!_pos pref n hnlt] using h1.1.2
    have hlt2 : 2 * pref[n] < pref[n + m + 1] := by
      simpa [getElem!_pos pref (n + m + 1) hnm1, getElem!_pos pref n hnlt] using h1.2
    rw [pref_sound (n + m) hnm, pref_sound n hnlt] at hlt1
    rw [pref_sound (n + m + 1) hnm1, pref_sound n hnlt] at hlt2
    constructor
    · rintro ⟨m', hm'⟩
      by_cases hle : m' ≤ m
      · have hmon : OMA.S_oeis_a309655.S (n + m') ≤ OMA.S_oeis_a309655.S (n + m) :=
          S_strictMono.monotone (by omega)
        omega
      · have hmon : OMA.S_oeis_a309655.S (n + m + 1) ≤ OMA.S_oeis_a309655.S (n + m') :=
          S_strictMono.monotone (by omega)
        omega
    · intro h; exact absurd h hmem

private def wch0 : List ℕ := [0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 31, 31, 31, 32, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 46, 46, 46]
private lemma wok0 : checkWChunk 0 wch0 = true := by decide
private lemma wlen0 : wch0.length = 128 := by decide
private def wch1 : List ℕ := [47, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 57, 57, 57, 58, 58, 59, 59, 59, 60, 60, 60, 61, 61, 61, 62, 62, 63, 63, 63, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 74, 74, 74, 75, 75, 76, 76, 76, 77, 77, 77, 78, 78, 79, 79, 79, 80, 80, 80, 81, 81, 81, 82, 82, 83, 83, 83, 84, 84, 85, 85, 85, 86, 86, 87, 87, 87, 88, 88, 88, 89, 89, 90, 90, 90, 91, 91, 91, 92, 92, 93, 93, 93, 94, 94, 94, 95]
private lemma wok1 : checkWChunk 128 wch1 = true := by decide
private lemma wlen1 : wch1.length = 128 := by decide
private def wch2 : List ℕ := [95, 95, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 100, 100, 100, 101, 101, 101, 102, 102, 103, 103, 103, 104, 104, 104, 105, 105, 106, 106, 106, 107, 107, 107, 108, 108, 109, 109, 109, 110, 110, 111, 111, 111, 112, 112, 113, 113, 113, 114, 114, 115, 115, 115, 116, 116, 116, 117, 117, 118, 118, 118, 119, 119, 120, 120, 120, 121, 121, 121, 122, 122, 123, 123, 123, 124, 124, 124, 125, 125, 126, 126, 126, 127, 127, 127, 128, 128, 129, 129, 129, 130, 130, 131, 131, 131, 132, 132, 132, 133, 133, 133, 134, 134, 135, 135, 135, 136, 136, 136, 137, 137, 138, 138, 138, 139, 139, 140, 140, 140, 141, 141, 141, 142, 142, 143, 143, 143]
private lemma wok2 : checkWChunk 256 wch2 = true := by decide
private lemma wlen2 : wch2.length = 128 := by decide
private def wch3 : List ℕ := [144, 144, 145, 145, 145, 146, 146, 147, 147, 147, 148, 148, 149, 149, 149, 150, 150, 150, 151, 151, 152, 152, 152, 153, 153, 153, 154, 154, 155, 155, 155, 156, 156, 156, 157, 157, 158, 158, 158, 159, 159, 159, 160, 160, 161, 161, 161, 162, 162, 163, 163, 163, 164, 164, 164, 165, 165, 166, 166, 166, 167, 167, 168, 168, 168, 169, 169, 169, 170, 170, 171, 171, 171, 172, 172, 173, 173, 173, 174, 174, 175, 175, 175, 176, 176, 176, 177, 177, 178, 178, 178, 179, 179, 180, 180, 180, 181, 181, 181, 182, 182, 183, 183, 183, 184, 184, 185, 185, 185, 186, 186, 187, 187, 187, 188, 188, 188, 189, 189, 190, 190, 190, 191, 191, 191, 192, 192, 193]
private lemma wok3 : checkWChunk 384 wch3 = true := by decide
private lemma wlen3 : wch3.length = 128 := by decide
private def wch4 : List ℕ := [193, 193, 194, 194, 194, 195, 195, 196, 196, 196, 197, 197, 197, 198, 198, 199, 199, 199, 200, 200, 201, 201, 201, 202, 202, 202, 203, 203, 204, 204, 204, 205, 205, 205, 206, 206, 207, 207, 207, 208, 208, 208, 209, 209, 210, 210, 210, 211, 211, 212, 212, 212, 213, 213, 213, 214, 214, 215, 215, 215, 216, 216, 216, 217, 217, 218, 218, 218, 219, 219, 220, 220, 220, 221, 221, 221, 222, 222, 223, 223, 223, 224, 224, 224, 225, 225, 226, 226, 226, 227, 227, 228, 228, 228, 229, 229, 230, 230, 230, 231, 231, 231, 232, 232, 233, 233, 233, 234, 234, 235, 235, 235, 236, 236, 236, 237, 237, 238, 238, 238, 239, 239, 240, 240, 240, 241, 241, 241]
private lemma wok4 : checkWChunk 512 wch4 = true := by decide
private lemma wlen4 : wch4.length = 128 := by decide
private def wch5 : List ℕ := [242, 242, 243, 243, 243, 244, 244, 245, 245, 245, 246, 246, 246, 247, 247, 248, 248, 248, 249, 249, 250, 250, 250, 251, 251, 252, 252, 252, 253, 253, 253, 254, 254, 255, 255, 255, 256, 256, 257, 257, 257, 258, 258, 258, 259, 259, 260, 260, 260, 261, 261, 261, 262, 262, 263, 263, 263, 264, 264, 265, 265, 265, 266, 266, 266, 267, 267, 268, 268, 268, 269, 269, 270, 270, 270, 271, 271, 272, 272, 272, 273, 273, 274, 274, 274, 275, 275, 275, 276, 276, 277, 277, 277, 278, 278, 279, 279, 279, 280, 280, 280, 281, 281, 282, 282, 282, 283, 283, 283, 284, 284, 285, 285, 285, 286, 286, 287, 287, 287, 288, 288, 288, 289, 289, 290, 290, 290, 291]
private lemma wok5 : checkWChunk 640 wch5 = true := by decide
private lemma wlen5 : wch5.length = 128 := by decide
private def wch6 : List ℕ := [291, 292, 292, 292, 293, 293, 293, 294, 294, 294, 295, 295, 296, 296, 296, 297, 297, 298, 298, 298, 299, 299, 299, 300, 300, 301, 301, 301, 302, 302, 303, 303, 303, 304, 304, 304, 305, 305, 306, 306, 306, 307, 307, 308, 308, 308, 309, 309, 309, 310, 310, 311, 311, 311, 312, 312, 313, 313, 313, 314, 314, 314, 315, 315, 316, 316, 316, 317, 317, 317, 318, 318, 319, 319, 319, 320, 320, 321, 321, 321, 322, 322, 322, 323, 323, 324, 324, 324, 325, 325, 326, 326, 326, 327, 327, 328, 328, 328, 329, 329, 329, 330, 330, 331, 331, 331, 332, 332, 333, 333, 333, 334, 334, 335, 335, 335, 336, 336, 336, 337, 337, 338, 338, 338, 339, 339, 340, 340]
private lemma wok6 : checkWChunk 768 wch6 = true := by decide
private lemma wlen6 : wch6.length = 128 := by decide
private def wch7 : List ℕ := [340, 341, 341, 341, 342, 342, 343, 343, 343, 344, 344, 345, 345, 345, 346, 346, 346, 347, 347, 348, 348, 348, 349, 349, 350, 350, 350, 351, 351, 352, 352, 352, 353, 353, 353, 354, 354, 355, 355, 355, 356, 356, 357, 357, 357, 358, 358, 359, 359, 359, 360, 360, 361, 361, 361, 362, 362, 362, 363, 363, 364, 364, 364, 365, 365, 366, 366, 366, 367, 367, 368, 368, 368, 369, 369, 369, 370, 370, 371, 371, 371, 372, 372, 373, 373, 373, 374, 374, 374, 375, 375, 376, 376, 376, 377, 377, 377, 378, 378, 379, 379, 379, 380, 380, 381]
private lemma wok7 : checkWChunk 896 wch7 = true := by decide
private lemma wlen7 : wch7.length = 105 := by decide

theorem h1 : OMA.R_oeis_a309655_R1.H1 := by
  intro n h1000
  have hq : n / 128 < 8 := by omega
  generalize hk : n / 128 = k at hq
  interval_cases k
  · exact solve_wchunk 0 wch0 wok0 (n - 0) (by rw [wlen0]; omega) (by omega)
  · exact solve_wchunk 128 wch1 wok1 (n - 128) (by rw [wlen1]; omega) (by omega)
  · exact solve_wchunk 256 wch2 wok2 (n - 256) (by rw [wlen2]; omega) (by omega)
  · exact solve_wchunk 384 wch3 wok3 (n - 384) (by rw [wlen3]; omega) (by omega)
  · exact solve_wchunk 512 wch4 wok4 (n - 512) (by rw [wlen4]; omega) (by omega)
  · exact solve_wchunk 640 wch5 wok5 (n - 640) (by rw [wlen5]; omega) (by omega)
  · exact solve_wchunk 768 wch6 wok6 (n - 768) (by rw [wlen6]; omega) (by omega)
  · exact solve_wchunk 896 wch7 wok7 (n - 896) (by rw [wlen7]; omega) (by omega)

end OeisA309655R1H1

theorem OMA.solution : OMA.R_oeis_a309655_R1.H1 := OeisA309655R1H1.h1
