import OMAReductions.R_oeis_a088104_R1

namespace OeisA088104R1H1

/-- Structural binary modular exponentiation for fast kernel reduction. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, mod, acc =>
      if exp = 0 then acc
      else powModAux fuel ((base * base) % mod) (exp / 2) mod
             (if exp % 2 = 1 then (acc * base) % mod else acc)

lemma powModAux_eq : ∀ (fuel base exp mod acc : ℕ),
    exp < 2 ^ fuel → acc < mod →
    powModAux fuel base exp mod acc = (acc * base ^ exp) % mod
  | 0, _, exp, _, acc, hexp, hacc => by
      have h0 : exp = 0 := by omega
      subst h0
      simp [powModAux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, base, exp, mod, acc, hexp, hacc => by
      unfold powModAux
      split_ifs with h0 hodd
      · subst h0
        simp [Nat.mod_eq_of_lt hacc]
      · have hmod : 0 < mod := by omega
        have hdiv : exp / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        rw [powModAux_eq fuel _ (exp / 2) mod _ hdiv (Nat.mod_lt _ hmod)]
        have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
        calc
          (acc * base % mod * ((base * base % mod) ^ (exp / 2))) % mod
              = (acc * base * (base * base) ^ (exp / 2)) % mod := by
                  simp [Nat.mul_mod, Nat.pow_mod]
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % mod := by
                  congr 1; rw [pow_succ, pow_mul, sq]; ring
          _ = (acc * base ^ exp) % mod := by rw [← hexp_eq]
      · have hmod : 0 < mod := by omega
        have hdiv : exp / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        rw [powModAux_eq fuel _ (exp / 2) mod _ hdiv hacc]
        have hexp_eq : exp = 2 * (exp / 2) := by omega
        calc
          (acc * ((base * base % mod) ^ (exp / 2))) % mod
              = (acc * (base * base) ^ (exp / 2)) % mod := by
                  simp [Nat.mul_mod, Nat.pow_mod]
          _ = (acc * base ^ (2 * (exp / 2))) % mod := by
                  congr 1; rw [pow_mul, sq]
          _ = (acc * base ^ exp) % mod := by rw [← hexp_eq]

/-- Proth's primality test: if 2^k ∣ P - 1, P < (2^k)^2, and ^((P-1)/2) ≡ -1 (mod P),
then P is prime. -/
lemma prime_of_proth {P k a : ℕ} (hP : 3 ≤ P) (hk : 1 ≤ k)
    (hdvd : 2 ^ k ∣ P - 1) (hsq : P < (2 ^ k) ^ 2)
    (hpow : powModAux 350 a ((P - 1) / 2) P 1 = P - 1)
    (hfuel : (P - 1) / 2 < 2 ^ 350) : P.Prime := by
  have hmod : a ^ ((P - 1) / 2) % P = P - 1 := by
    have := powModAux_eq 350 a ((P - 1) / 2) P 1 hfuel (by omega)
    simpa [hpow] using this.symm
  have h2dvd : 2 ∣ P - 1 := dvd_trans (dvd_pow_self 2 (by omega)) hdvd
  have hPodd : P % 2 = 1 := by omega
  by_contra hnp
  let r := P.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrP : r ∣ P := Nat.minFac_dvd P
  have hrsq : r * r ≤ P := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hrlt : r < 2 ^ k := by
    by_contra hge
    push Not at hge
    have := Nat.mul_le_mul hge hge
    rw [sq] at hsq
    omega
  have hrne2 : r ≠ 2 := by
    intro h2
    have : 2 ∣ P := h2 ▸ hrP
    omega
  have hrodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hrne2
    · exact hodd
  have : Fact r.Prime := ⟨hr⟩
  have hcast : ((a : ZMod r) ^ ((P - 1) / 2)) = -1 := by
    have h1 : (a ^ ((P - 1) / 2) + 1) % P = 0 := by
      rw [Nat.add_mod, hmod]
      have : P - 1 + 1 % P = P := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [this, Nat.mod_self]
    have h2 : r ∣ a ^ ((P - 1) / 2) + 1 := dvd_trans hrP (Nat.dvd_of_mod_eq_zero h1)
    have h3 : ((a ^ ((P - 1) / 2) + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h2
    push_cast at h3
    exact eq_neg_of_add_eq_zero_left h3
  have ha0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : (P - 1) / 2 ≠ 0)] at hcast
    exact one_ne_zero (neg_eq_zero.mp hcast.symm)
  let u : (ZMod r)ˣ := Units.mk0 (a : ZMod r) ha0
  have hu_half : u ^ ((P - 1) / 2) = -1 := by
    ext; simpa [u] using hcast
  have hu_ne : u ^ ((P - 1) / 2) ≠ 1 := by
    rw [hu_half]
    intro heq
    have h1 : (-1 : ZMod r) = 1 := congrArg Units.val heq
    have h2 : ((2 : ℕ) : ZMod r) = 0 := by
      calc ((2 : ℕ) : ZMod r) = (1 : ZMod r) + 1 := by norm_num
      _ = (-1 : ZMod r) + 1 := congrArg (· + (1 : ZMod r)) h1.symm
      _ = 0 := neg_add_cancel 1
    have h3 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2
    have := Nat.le_of_dvd (by decide) h3
    have := hr.two_le
    omega
  have hu_full : u ^ (P - 1) = 1 := by
    have heq : P - 1 = ((P - 1) / 2) * 2 := by omega
    rw [heq, pow_mul, hu_half]
    norm_num
  have hd_dvd : orderOf u ∣ P - 1 := orderOf_dvd_of_pow_eq_one hu_full
  have hd_ndvd : ¬ (orderOf u ∣ (P - 1) / 2) := fun h => hu_ne (orderOf_dvd_iff_pow_eq_one.mp h)
  have h2k_dvd : 2 ^ k ∣ orderOf u := by
    obtain ⟨m, hm⟩ := hdvd
    have hhalf : (P - 1) / 2 = 2 ^ (k - 1) * m := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
      rw [hm, this, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [hm] at hd_dvd
    rw [hhalf] at hd_ndvd
    have hd_pos : 0 < orderOf u := orderOf_pos u
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · omega
      · exact hpos
    have hpadic : (orderOf u).factorization 2 ≥ k := by
      by_contra hlt
      push Not at hlt
      have hle : (orderOf u).factorization 2 ≤ k - 1 := by omega
      apply hd_ndvd
      rw [← Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity)]
      intro q
      by_cases hq2 : q = 2
      · subst hq2
        rw [Nat.factorization_mul (by positivity) hm_pos.ne', Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        omega
      · have hle_all := (Nat.factorization_le_iff_dvd hd_pos.ne' (by positivity)).mpr hd_dvd q
        rw [Nat.factorization_mul (by positivity) hm_pos.ne', Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq2, zero_add] at hle_all
        rw [Nat.factorization_mul (by positivity) hm_pos.ne', Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq2, zero_add]
        exact hle_all
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').mpr hpadic
  have hd_lag : orderOf u ∣ r - 1 := by
    have hcard : Fintype.card (ZMod r)ˣ = r - 1 := ZMod.card_units r
    simpa [hcard] using orderOf_dvd_card (x := u)
  have hle : 2 ^ k ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) (dvd_trans h2k_dvd hd_lag)
  omega

def primes100 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private def isPrime541 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19, 23].all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime541_iff {n : ℕ} (hn : n ≤ 541) : isPrime541 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime541, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hle : n.minFac ≤ 23 := by nlinarith
    have hmem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by
      have hall : ∀ q ∈ Finset.range 24, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide
      exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
    rcases h.2 n.minFac hmem with hnot | hmod
    · exact hnot hsq
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    simp only [isPrime541, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne]
    refine ⟨hp.two_le, fun p hpmem => ?_⟩
    by_cases hsq : p * p ≤ n
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hp2 : 2 ≤ p := by
        have hall : ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), 2 ≤ q := by decide
        exact hall p hpmem
      rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself
      · omega
      · subst hself; nlinarith
    · left; exact hsq

set_option maxRecDepth 4000 in
private lemma primes100_eq_filter :
    primes100 = (List.range 542).filter isPrime541 := by decide

private lemma primes100_length : primes100.length = 100 := by decide

lemma pr_eq_get {n : ℕ} (h1 : 1 ≤ n) (h100 : n ≤ 100) :
    OMA.S_oeis_a088104.pr n = primes100[n - 1]'(by rw [primes100_length]; omega) := by
  let k := n - 1
  have hk : k < primes100.length := by rw [primes100_length]; omega
  let p := primes100[k]
  have hp_mem : p ∈ (List.range 542).filter isPrime541 := by
    rw [← primes100_eq_filter]; exact List.getElem_mem hk
  have hp_lt : p < 542 := List.mem_range.mp (List.mem_filter.mp hp_mem).1
  have hp : p.Prime := (isPrime541_iff (by omega)).mp (List.mem_filter.mp hp_mem).2
  have hcount : Nat.count Nat.Prime p = k := by
    rw [Nat.count_eq_card_filter_range]
    have hnodup : primes100.Nodup := by
      rw [primes100_eq_filter]
      exact (List.nodup_range (n := 542)).filter _
    have hsorted : primes100.Pairwise (· < ·) := by
      rw [primes100_eq_filter]
      exact List.pairwise_lt_range.filter _
    have hset : (Finset.range p).filter Nat.Prime = (primes100.take k).toFinset := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hqp, hq⟩
        have hqmem : q ∈ primes100 := by
          rw [primes100_eq_filter, List.mem_filter, List.mem_range]
          exact ⟨by omega, (isPrime541_iff (by omega)).mpr hq⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqmem
        have hjk : j < k := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have := List.pairwise_iff_getElem.mp hsorted k j hk hj hlt
            omega
        exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
      · intro hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hmem
        have hjk : j < k := by omega
        have hjlen : j < primes100.length := by omega
        have hlt : primes100[j] < p := List.pairwise_iff_getElem.mp hsorted j k hjlen hk hjk
        have hqmem : primes100[j] ∈ (List.range 542).filter isPrime541 := by
          rw [← primes100_eq_filter]; exact List.getElem_mem hjlen
        have hqlt : primes100[j] < 542 := List.mem_range.mp (List.mem_filter.mp hqmem).1
        exact ⟨hlt, (isPrime541_iff (by omega)).mp (List.mem_filter.mp hqmem).2⟩
    rw [hset, List.toFinset_card_of_nodup hnodup.take, List.length_take, Nat.min_eq_left (by omega)]
  change Nat.nth Nat.Prime k = p
  rw [← hcount]
  exact Nat.nth_count hp

def prothTable : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7, 17, 2, 8033, 11, 5),
  (8, 19, 2, 70977, 13, 5),
  (9, 23, 2, 391809, 15, 3),
  (10, 29, 2, 623361, 17, 3),
  (11, 31, 2, 3770881, 18, 3),
  (12, 37, 2, 19401729, 20, 7),
  (13, 41, 2, 3463169, 22, 7),
  (14, 43, 2, 88494081, 24, 7),
  (15, 47, 2, 955555841, 25, 7),
  (16, 53, 2, 649117697, 27, 5),
  (17, 59, 2, 6010470401, 29, 11),
  (18, 61, 2, 1594032129, 31, 7),
  (19, 67, 2, 431726133249, 32, 17),
  (20, 71, 2, 1376860241921, 34, 17),
  (21, 73, 2, 1050871857153, 36, 5),
  (22, 79, 2, 2329718816769, 37, 7),
  (23, 83, 2, 3130261504001, 39, 7),
  (24, 89, 2, 184821162704897, 41, 5),
  (25, 97, 2, 636173131186177, 43, 3),
  (26, 101, 3, 67537278599169, 43, 3),
  (27, 103, 3, 682127662252033, 44, 3),
  (28, 107, 3, 3719411915554817, 46, 5),
  (29, 109, 3, 714909855776769, 48, 7),
  (30, 113, 3, 8836902056624129, 49, 13),
  (31, 127, 3, 50614751037751297, 51, 3),
  (32, 131, 3, 1224367014802358273, 53, 5),
  (33, 137, 3, 913295743261868033, 54, 5),
  (34, 139, 3, 2169664201293824001, 56, 19),
  (35, 149, 3, 3627818734443298817, 58, 5),
  (36, 151, 3, 11381525457359863809, 59, 7),
  (37, 157, 3, 125537747992710217729, 61, 3),
  (38, 163, 3, 337278902981269389313, 63, 3),
  (39, 167, 3, 701672991957494792193, 64, 3),
  (40, 173, 3, 928891935519955484673, 66, 3),
  (41, 179, 3, 5521659166854402277377, 68, 3),
  (42, 181, 3, 243949929039712141443073, 70, 3),
  (43, 191, 3, 84417051230023249297409, 71, 11),
  (44, 193, 3, 440804266343152597598209, 73, 3),
  (45, 197, 3, 1950889125939066582335489, 75, 19),
  (46, 199, 3, 17480103572721238259269633, 76, 3),
  (47, 211, 3, 7890172018949963342938113, 78, 5),
  (48, 223, 3, 43354096861143113253519361, 80, 3),
  (49, 227, 3, 203424740172491971484450817, 81, 3),
  (50, 229, 3, 557256288234274032420126721, 83, 3),
  (51, 233, 3, 172571378594742036246560769, 85, 3),
  (52, 239, 3, 4151394189693776131268804609, 86, 7),
  (53, 241, 3, 29121951759579948494742355969, 88, 3),
  (54, 251, 3, 38669232376024095557729386497, 90, 3),
  (55, 257, 3, 28864549173419176269809975297, 91, 5),
  (56, 263, 3, 562837148122077385109335441409, 93, 19),
  (57, 269, 3, 992165410958763636806930923521, 95, 3),
  (58, 271, 3, 343722595188874025302407249921, 96, 7),
  (59, 277, 3, 60107962156861623801184845299713, 98, 3),
  (60, 281, 3, 36175033232042196753205321269249, 100, 3),
  (61, 283, 3, 341904343642509312050293395947521, 101, 3),
  (62, 293, 3, 38490271699476153995154283298817, 103, 3),
  (63, 307, 3, 1106186761886931243173665663090689, 105, 7),
  (64, 311, 3, 4430217916996224259251042737192961, 106, 3),
  (65, 313, 3, 5789374525232760738160283563851777, 108, 5),
  (66, 317, 3, 156049301947687891166325470539022337, 110, 3),
  (67, 331, 3, 135298607118573330370436050716721153, 111, 3),
  (68, 337, 3, 3805624024557344478288060292213506049, 113, 3),
  (69, 347, 3, 10166759873998373913684372622049017857, 115, 3),
  (70, 349, 3, 1567192012380308761314948954095353857, 117, 5),
  (71, 353, 3, 11493463236463037076995955814414942209, 118, 3),
  (72, 359, 3, 232700479482331942474348360679127252993, 120, 3),
  (73, 367, 3, 914428467184655828672524597321883713537, 122, 3),
  (74, 373, 3, 472025896461569668411958411363799269377, 123, 3),
  (75, 379, 3, 2600374686484135979568220267810985607169, 125, 3),
  (76, 383, 3, 9659349625644855086161175424289982119937, 127, 5),
  (77, 389, 3, 16039132666504961919203811780719584215041, 128, 11),
  (78, 397, 3, 525727557541371467076673474414505550151681, 130, 3),
  (79, 401, 3, 1381504824934237139470679855840032353943553, 132, 5),
  (80, 409, 3, 1699181903021825938738593343826256684122113, 133, 3),
  (81, 419, 3, 115637912168817210571051006342969270730753, 135, 5),
  (82, 421, 3, 13442860000524578104821476086679009503477761, 137, 7),
  (83, 431, 3, 32689653587996853568514608118437452112199681, 138, 11),
  (84, 433, 3, 192411573503424796069871904093675103685967873, 140, 5),
  (85, 439, 3, 224176126709110382370014234883643858936135681, 142, 3),
  (86, 443, 3, 81870403252449620393802424631750102664347649, 143, 3),
  (87, 449, 3, 7457795544972538963601200219518130542407057409, 145, 3),
  (88, 457, 3, 10294469515367463332384940233669792595273842689, 147, 3),
  (89, 461, 3, 12473782757868135059457990960686793564687958017, 148, 3),
  (90, 463, 3, 62021885708375906801534922386524445939117064193, 150, 3),
  (91, 467, 3, 847383124706436548692950315746950616801211318273, 152, 3),
  (92, 479, 3, 850721616331199750471915046969598090665468624897, 153, 3),
  (93, 487, 3, 8359487373589958878761948125698135713143425335297, 155, 5),
  (94, 491, 3, 11996236339823899483051687725763596632747344396289, 157, 7),
  (95, 499, 3, 2610338255872383663375513661577332534246587236353, 158, 3),
  (96, 503, 3, 3848264265952032954221585272144472718435533455361, 160, 7),
  (97, 509, 3, 257103487179024577430205449333766919253842752176129, 162, 11),
  (98, 521, 3, 2453718732299796967340126619479691597545151102189569, 163, 11),
  (99, 523, 3, 2360675798390441772014633187647390034837491542917121, 165, 3),
  (100, 541, 3, 15409715591649464245743251641808393481810410609836033, 167, 3)
]

def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, p, L, t, k, a) := row
  let shift := 10 ^ (n - L)
  let P := p * shift + t
  let M := 2 ^ k
  decide (p = primes100[n - 1]!) &&
  decide ((Nat.digits 10 p).length = L) &&
  decide (t < shift) &&
  decide (3 ≤ P) &&
  decide (1 ≤ k) &&
  decide ((P - 1) % M = 0) &&
  decide (P < M * M) &&
  decide ((P - 1) / 2 < 2 ^ 175 * 2 ^ 175) &&
  decide (powModAux 350 a ((P - 1) / 2) P 1 = P - 1)

def checkTableFrom : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, row :: rest => decide (row.1 = n) && checkRow row && checkTableFrom (n + 1) rest

set_option maxRecDepth 8000 in
lemma prothTable_ok : checkTableFrom 7 prothTable = true := by decide

lemma prothTable_len : prothTable.length = 94 := by decide

lemma checkTableFrom_get {n0 : ℕ} :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (i : ℕ) (hi : i < L.length),
      checkTableFrom n0 L = true → (L[i]).1 = n0 + i ∧ checkRow L[i] = true
  | [], _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | row :: rest, 0, _, h => by
      simp only [checkTableFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using ⟨h.1.1, h.1.2⟩
  | _ :: rest, i + 1, hi, h => by
      simp only [checkTableFrom, Bool.and_eq_true] at h
      have ih := checkTableFrom_get rest i (by simpa using hi) h.2
      have heq : n0 + 1 + i = n0 + (i + 1) := by omega
      simpa [heq] using ih

lemma solve_proth {n : ℕ} (h7 : 7 ≤ n) (h100 : n ≤ 100) :
    ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (OMA.S_oeis_a088104.pr n)).length) ∧
      (OMA.S_oeis_a088104.pr n * 10 ^ (n - (Nat.digits 10 (OMA.S_oeis_a088104.pr n)).length) + t).Prime := by
  let idx := n - 7
  have hidx : idx < prothTable.length := by rw [prothTable_len]; omega
  obtain ⟨hn_eq, hrow⟩ := checkTableFrom_get prothTable idx hidx prothTable_ok
  rcases hget : prothTable[idx] with ⟨n', p, L, t, k, a⟩
  rw [hget] at hn_eq hrow
  have hn' : n' = n := by dsimp at hn_eq; omega
  subst n'
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp_eq, hL_eq⟩, ht_lt⟩, hP3⟩, hk1⟩, hmod⟩, hsq⟩, hfuel⟩, hpow⟩ := hrow
  have hpr : OMA.S_oeis_a088104.pr n = p := by
    rw [pr_eq_get (by omega) h100, hp_eq]
    have hlt : n - 1 < primes100.length := by rw [primes100_length]; omega
    simp [hlt]
  have hfuel' : (p * 10 ^ (n - L) + t - 1) / 2 < 2 ^ 350 := by
    rw [show (2 : ℕ) ^ 350 = 2 ^ 175 * 2 ^ 175 by rw [← pow_add]]
    exact hfuel
  rw [hpr, hL_eq]
  refine ⟨t, ht_lt, prime_of_proth hP3 hk1 (Nat.dvd_of_mod_eq_zero hmod) (by simpa [sq] using hsq) hpow hfuel'⟩

end OeisA088104R1H1

open OeisA088104R1H1 in
theorem OMA.solution : OMA.R_oeis_a088104_R1.H1 := by
  intro n h1 h100
  by_cases h7 : 7 ≤ n
  · exact solve_proth h7 h100
  · have hpr := pr_eq_get h1 h100
    interval_cases n
    · rw [hpr]; exact ⟨0, by norm_num [primes100], by norm_num [primes100]⟩
    · rw [hpr]; exact ⟨1, by norm_num [primes100], by norm_num [primes100]⟩
    · rw [hpr]; exact ⟨3, by norm_num [primes100], by norm_num [primes100]⟩
    · rw [hpr]; exact ⟨1, by norm_num [primes100], by norm_num [primes100]⟩
    · rw [hpr]; exact ⟨3, by norm_num [primes100], by norm_num [primes100]⟩
    · rw [hpr]; exact ⟨3, by norm_num [primes100], by norm_num [primes100]⟩
