import OMAReductions.R_oeis_a240545_R1

namespace OeisA240545R1H1

set_option maxRecDepth 8000

private def sp97 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def isPrime10000 (n : ℕ) : Bool :=
  2 ≤ n && sp97.all (fun p => !(p * p ≤ n) || n % p != 0)

private lemma isPrime10000_sound {n : ℕ} (hn : n ≤ 10000) (h : isPrime10000 n = true) : n.Prime := by
  simp only [isPrime10000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ 101 := by nlinarith
  have hmem : n.minFac ∈ sp97 := by
    have hall : ∀ q ∈ Finset.range 102, q.Prime → q ∈ sp97 := by decide
    exact hall n.minFac (Finset.mem_range.mpr (by omega)) hp
  rcases h.2 n.minFac hmem with hnot | hmod
  · exact hnot hsq
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
      if e == 0 then 1 % m
      else
        let h := modPowAux fuel a (e / 2) m
        let sq := (h * h) % m
        if e % 2 == 0 then sq else (sq * a) % m

private def modPow (a e m : ℕ) : ℕ := modPowAux 30 a e m

private lemma modPowAux_lt : ∀ fuel a e m, 0 < m → modPowAux fuel a e m < m
  | 0, _, _, m, hm => Nat.mod_lt _ hm
  | fuel + 1, a, e, m, hm => by
      simp only [modPowAux]
      split_ifs <;> exact Nat.mod_lt _ hm

private lemma modPow_lt (a e m : ℕ) (hm : 0 < m) : modPow a e m < m :=
  modPowAux_lt 30 a e m hm

private lemma modPowAux_spec : ∀ fuel a e m, e < 2 ^ fuel →
    ((a : ZMod m) ^ e) = (modPowAux fuel a e m : ZMod m)
  | 0, a, e, m, hlt => by
      have he0 : e = 0 := by omega
      subst he0; simp [modPowAux]
  | fuel + 1, a, e, m, hlt => by
      simp only [modPowAux]
      split_ifs with he0 hev
      · have h0 : e = 0 := by simpa using he0
        subst h0; simp
      · have hdiv : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have ih1 := modPowAux_spec fuel a (e / 2) m hdiv
        have h2 : e = e / 2 + e / 2 := by
          have : e % 2 = 0 := by simpa using hev
          omega
        conv_lhs => rw [h2, pow_add, ih1]
        simp [ZMod.natCast_mod]
      · have hdiv : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have ih1 := modPowAux_spec fuel a (e / 2) m hdiv
        have h2 : e = (e / 2 + e / 2) + 1 := by
          have : e % 2 ≠ 0 := by simpa using hev
          omega
        conv_lhs => rw [h2, pow_succ, pow_add, ih1]
        simp [ZMod.natCast_mod]

private lemma modPow_spec (a e m : ℕ) (he : e < 2 ^ 30) :
    ((a : ZMod m) ^ e) = (modPow a e m : ZMod m) :=
  modPowAux_spec 30 a e m he

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ (L : List (ℕ × ℕ)), (∀ qe ∈ L, qe.1.Prime) →
      q ∣ (L.map fun qe => qe.1 ^ qe.2).prod → ∃ qe ∈ L, qe.1 = q
  | [], _, hdvd => by
      simp at hdvd
      exact absurd hdvd hq.ne_one
  | qe :: rest, hpr, hdvd => by
      simp only [List.map_cons, List.prod_cons] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · have hq1 : q ∣ qe.1 := hq.dvd_of_dvd_pow h1
        have hqe : qe.1.Prime := hpr qe List.mem_cons_self
        have heq : q = qe.1 := (Nat.prime_dvd_prime_iff_eq hq hqe).mp hq1
        exact ⟨qe, List.mem_cons_self, heq.symm⟩
      · obtain ⟨x, hx, hxeq⟩ := prime_dvd_list_prod hq rest
          (fun y hy => hpr y (List.mem_cons_of_mem qe hy)) h2
        exact ⟨x, List.mem_cons_of_mem qe hx, hxeq⟩

private lemma lucas_cert {p a : ℕ} {facs : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p) (hp30 : p < 2 ^ 30)
    (hprod : (facs.map fun qe => qe.1 ^ qe.2).prod = p - 1)
    (hpr : ∀ qe ∈ facs, qe.1.Prime)
    (ha1 : modPow a (p - 1) p = 1)
    (ha2 : facs.all (fun qe => modPow a ((p - 1) / qe.1) p != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [modPow_spec a (p - 1) p (by omega), ha1]; simp
  · intro q hq hdvd
    rw [← hprod] at hdvd
    obtain ⟨qe, hqe, rfl⟩ := prime_dvd_list_prod hq facs hpr hdvd
    simp only [List.all_eq_true, bne_iff_ne] at ha2
    have hne : modPow a ((p - 1) / qe.1) p ≠ 1 := ha2 qe hqe
    have hlt : modPow a ((p - 1) / qe.1) p < p := modPow_lt a ((p - 1) / qe.1) p (by omega)
    rw [modPow_spec a ((p - 1) / qe.1) p (by have := Nat.div_le_self (p - 1) qe.1; omega)]
    intro heq
    have hmod : modPow a ((p - 1) / qe.1) p % p = 1 % p := by
      have : ((modPow a ((p - 1) / qe.1) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
      exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp this
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at hmod
    exact hne hmod

-- Partition DP: P n m = partitions of n with all parts <= m
private abbrev P (n m : ℕ) : Type :=
  { π : Nat.Partition n // ∀ x ∈ π.parts, x ≤ m }

private lemma card_P_zero (m : ℕ) : Fintype.card (P 0 m) = 1 := by
  have : Unique (P 0 m) :=
    { default := ⟨⟨0, by simp, by simp⟩, by simp⟩
      uniq := fun ⟨π, _⟩ => by
        apply Subtype.ext
        ext1
        have hsum : π.parts.sum = 0 := π.parts_sum
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos : 0 < x := π.parts_pos hx
        have hle : x ≤ π.parts.sum := Multiset.le_sum_of_mem hx
        omega }
  exact Fintype.card_unique

private lemma card_P_succ_zero (n : ℕ) : Fintype.card (P (n + 1) 0) = 0 := by
  have : IsEmpty (P (n + 1) 0) := ⟨fun ⟨π, hle⟩ => by
    have hne : π.parts ≠ 0 := by
      intro h0
      have := π.parts_sum
      rw [h0] at this
      simp at this
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := π.parts_pos hx
    have hx0 := hle x hx
    omega⟩
  exact Fintype.card_eq_zero

private lemma card_P_succ_succ (n m : ℕ) :
    Fintype.card (P (n + 1) (m + 1)) =
    Fintype.card (P (n + 1) m) + if m ≤ n then Fintype.card (P (n - m) (m + 1)) else 0 := by
  by_cases hmn : m ≤ n
  · rw [if_pos hmn]
    rw [← Fintype.card_sum]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨π, hle⟩ =>
          if hmem : m + 1 ∈ π.parts then
            Sum.inr ⟨⟨π.parts.erase (m + 1),
              fun hx => π.parts_pos (Multiset.mem_of_mem_erase hx),
              by
                have hsum := Multiset.sum_erase hmem
                have htot := π.parts_sum
                omega⟩,
              fun x hx => hle x (Multiset.mem_of_mem_erase hx)⟩
          else
            Sum.inl ⟨π, fun x hx => by
              have h1 := hle x hx
              have hne : x ≠ m + 1 := fun heq => hmem (heq ▸ hx)
              omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨π, hle⟩ => ⟨π, fun x hx => le_trans (hle x hx) (Nat.le_succ m)⟩
          | Sum.inr ⟨π, hle⟩ =>
              ⟨⟨(m + 1) ::ₘ π.parts,
                fun hx => by
                  rcases Multiset.mem_cons.mp hx with rfl | hx'
                  · omega
                  · exact π.parts_pos hx',
                by
                  simp only [Multiset.sum_cons, π.parts_sum]
                  omega⟩,
                fun x hx => by
                  rcases Multiset.mem_cons.mp hx with rfl | hx'
                  · exact le_rfl
                  · exact hle x hx'⟩
        left_inv := fun ⟨π, hle⟩ => by
          dsimp only
          split_ifs with hmem
          · apply Subtype.ext; ext1; exact Multiset.cons_erase hmem
          · rfl
        right_inv := fun s => by
          cases s with
          | inl p =>
              dsimp only
              have hnot : m + 1 ∉ p.1.parts := fun hmem => by
                have := p.2 (m + 1) hmem; omega
              rw [dif_neg hnot]
          | inr p =>
              dsimp only
              have hmem : m + 1 ∈ (m + 1) ::ₘ p.1.parts := Multiset.mem_cons_self _ _
              rw [dif_pos hmem]
              congr 1; apply Subtype.ext; ext1
              exact Multiset.erase_cons_head _ _ }
  · rw [if_neg hmn, Nat.add_zero]
    exact Fintype.card_congr (show P (n + 1) (m + 1) ≃ P (n + 1) m from
      { toFun := fun ⟨π, hle⟩ => ⟨π, fun x hx => by
          have h1 := hle x hx
          have h2 : x ≤ π.parts.sum := Multiset.le_sum_of_mem hx
          have h3 := π.parts_sum
          omega⟩
        invFun := fun ⟨π, hle⟩ => ⟨π, fun x hx => le_trans (hle x hx) (Nat.le_succ m)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

private lemma card_partition_eq {n m : ℕ} (hnm : n ≤ m) :
    OMA.S_oeis_a240545.p n = Fintype.card (P n m) := by
  change Fintype.card (Nat.Partition n) = Fintype.card (P n m)
  exact Fintype.card_congr (show Nat.Partition n ≃ P n m from
    { toFun := fun π => ⟨π, fun x hx => by
        have h1 : x ≤ π.parts.sum := Multiset.le_sum_of_mem hx
        have h2 := π.parts_sum
        omega⟩
      invFun := fun ⟨π, _⟩ => π
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

private def stepRowRev (m : ℕ) : List ℕ → List ℕ → List ℕ
  | [], rev => rev
  | x :: xs, rev =>
      let v := x + rev[m]!
      stepRowRev m xs (v :: rev)

private def stepRow (m : ℕ) (prev : List ℕ) : List ℕ :=
  (stepRowRev m prev []).reverse

private lemma stepRowRev_spec (m : ℕ) :
    ∀ (xs rev : List ℕ),
      (∀ j (hj : j < xs.length), xs[j] = Fintype.card (P (rev.length + j) m)) →
      (∀ k (hk : k < rev.length), rev[k] = Fintype.card (P (rev.length - 1 - k) (m + 1))) →
      (stepRowRev m xs rev).length = rev.length + xs.length ∧
      ∀ k (hk : k < (stepRowRev m xs rev).length),
        (stepRowRev m xs rev)[k] = Fintype.card (P (rev.length + xs.length - 1 - k) (m + 1))
  | [], rev, _, hrev => by
      simpa [stepRowRev] using hrev
  | x :: xs, rev, hxs, hrev => by
      simp only [stepRowRev]
      have hx0 : x = Fintype.card (P rev.length m) := by
        have h0 := hxs 0 (by simp)
        simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
      have hv : x + rev[m]! = Fintype.card (P rev.length (m + 1)) := by
        cases hlen : rev.length with
        | zero =>
            have hrevnil : rev = [] := List.eq_nil_of_length_eq_zero hlen
            subst hrevnil
            rw [hx0]
            simp [card_P_zero]
        | succ n' =>
            rw [hx0, hlen, card_P_succ_succ]
            by_cases hmn : m ≤ n'
            · rw [if_pos hmn]
              have hmlt : m < rev.length := by omega
              rw [getElem!_pos rev m hmlt, hrev m hmlt]
              have hsub : rev.length - 1 - m = n' - m := by omega
              rw [hsub]
            · rw [if_neg hmn, Nat.add_zero]
              rw [getElem!_neg rev m (by omega)]
              simp
      have hxs' : ∀ j (hj : j < xs.length), xs[j] = Fintype.card (P (((x + rev[m]!) :: rev).length + j) m) := by
        intro j hj
        have := hxs (j + 1) (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hrev' : ∀ k (hk : k < ((x + rev[m]!) :: rev).length),
          ((x + rev[m]!) :: rev)[k] = Fintype.card (P (((x + rev[m]!) :: rev).length - 1 - k) (m + 1)) := by
        intro k hk
        cases k with
        | zero => simpa using hv
        | succ k' =>
            have hk' : k' < rev.length := by simpa using hk
            have := hrev k' hk'
            simpa [Nat.sub_sub, Nat.add_comm] using this
      have ih := stepRowRev_spec m xs ((x + rev[m]!) :: rev) hxs' hrev'
      refine ⟨?_, ?_⟩
      · have := ih.1; simp at this ⊢; omega
      · intro k hk
        have := ih.2 k hk
        have heq : ((x + rev[m]!) :: rev).length + xs.length - 1 - k =
            rev.length + (x :: xs).length - 1 - k := by simp [Nat.add_comm, Nat.add_left_comm]
        rwa [heq] at this

private lemma stepRow_spec (m : ℕ) (prev : List ℕ)
    (hprev : ∀ k (hk : k < prev.length), prev[k] = Fintype.card (P k m)) :
    (stepRow m prev).length = prev.length ∧
    ∀ k (hk : k < (stepRow m prev).length),
      (stepRow m prev)[k] = Fintype.card (P k (m + 1)) := by
  have hspec := stepRowRev_spec m prev [] (by simpa using hprev) (by simp)
  unfold stepRow
  refine ⟨by simp [hspec.1], fun k hk => ?_⟩
  rw [List.getElem_reverse]
  have h1 := hspec.2 ((stepRowRev m prev []).length - 1 - k) (by simp at hk; omega)
  have hlen := hspec.1
  simp only [List.length_nil, Nat.zero_add] at hlen h1
  simp only [List.length_reverse] at hk
  have heq : prev.length - 1 - ((stepRowRev m prev []).length - 1 - k) = k := by omega
  rwa [heq] at h1

private def buildRow : ℕ → List ℕ
  | 0 => 1 :: List.replicate 89 0
  | m + 1 => stepRow m (buildRow m)

private lemma buildRow_spec (m : ℕ) :
    (buildRow m).length = 90 ∧
    ∀ k (hk : k < (buildRow m).length), (buildRow m)[k] = Fintype.card (P k m) := by
  induction m with
  | zero =>
      refine ⟨by decide, fun k hk => ?_⟩
      cases k with
      | zero => simp [buildRow, card_P_zero]
      | succ k' =>
          simp only [buildRow, List.getElem_cons_succ, List.getElem_replicate]
          exact (card_P_succ_zero k').symm
  | succ m ih =>
      have hs := stepRow_spec m (buildRow m) ih.2
      exact ⟨by rw [buildRow, hs.1, ih.1], hs.2⟩

private def partTable : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925]

set_option maxHeartbeats 2000000 in
private lemma partTable_eq : partTable = buildRow 89 := by decide

private lemma partTable_len : partTable.length = 90 := by decide

private lemma partTable_sound {k : ℕ} (hk : k < 90) :
    partTable[k]'(by rw [partTable_len]; exact hk) = OMA.S_oeis_a240545.p k := by
  have hspec := buildRow_spec 89
  have h1 : partTable[k]'(by rw [partTable_len]; exact hk) =
      (buildRow 89)[k]'(by rw [hspec.1]; exact hk) := by
    simp [partTable_eq]
  rw [h1, hspec.2 k (by rw [hspec.1]; exact hk), card_partition_eq (m := 89) (by omega)]

private lemma prime_13003 : (13003 : ℕ).Prime := by
  refine lucas_cert (a := 5) (facs := [(2, 1), (3, 1), (11, 1), (197, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_13729 : (13729 : ℕ).Prime := by
  refine lucas_cert (a := 23) (facs := [(2, 5), (3, 1), (11, 1), (13, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_16843 : (16843 : ℕ).Prime := by
  refine lucas_cert (a := 2) (facs := [(2, 1), (3, 1), (7, 1), (401, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_23311 : (23311 : ℕ).Prime := by
  refine lucas_cert (a := 3) (facs := [(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_38653 : (38653 : ℕ).Prime := by
  refine lucas_cert (a := 2) (facs := [(2, 2), (3, 1), (3221, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_76519 : (76519 : ℕ).Prime := by
  refine lucas_cert (a := 3) (facs := [(2, 1), (3, 3), (13, 1), (109, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_89519 : (89519 : ℕ).Prime := by
  refine lucas_cert (a := 11) (facs := [(2, 1), (11, 1), (13, 1), (313, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_90289 : (90289 : ℕ).Prime := by
  refine lucas_cert (a := 23) (facs := [(2, 4), (3, 3), (11, 1), (19, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_105691 : (105691 : ℕ).Prime := by
  refine lucas_cert (a := 2) (facs := [(2, 1), (3, 1), (5, 1), (13, 1), (271, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_125777 : (125777 : ℕ).Prime := by
  refine lucas_cert (a := 3) (facs := [(2, 4), (7, 1), (1123, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_126517 : (126517 : ℕ).Prime := by
  refine lucas_cert (a := 2) (facs := [(2, 2), (3, 1), (13, 1), (811, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_451771 : (451771 : ℕ).Prime := by
  refine lucas_cert (a := 2) (facs := [(2, 1), (3, 1), (5, 1), (11, 1), (37, 2)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_968147 : (968147 : ℕ).Prime := by
  refine lucas_cert (a := 2) (facs := [(2, 1), (367, 1), (1319, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private lemma prime_2325203 : (2325203 : ℕ).Prime := by
  refine lucas_cert (a := 5) (facs := [(2, 1), (11, 1), (105691, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact prime_105691

private lemma prime_49997509 : (49997509 : ℕ).Prime := by
  refine lucas_cert (a := 10) (facs := [(2, 2), (3, 1), (11, 1), (29, 1), (37, 1), (353, 1)]) (by omega) (by omega) (by decide) ?_ (by decide) (by decide)
  intro qe hqe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
  rcases hqe with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)
  · exact isPrime10000_sound (by omega) (by decide)

private def bigPrimes : List ℕ := [13003, 13729, 16843, 23311, 38653, 76519, 89519, 90289, 105691, 125777, 126517, 451771, 968147, 2325203, 49997509]
private lemma bigPrimes_sound {q : ℕ} (hq : q ∈ bigPrimes) : q.Prime := by
  simp only [bigPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_13003
  · exact prime_13729
  · exact prime_16843
  · exact prime_23311
  · exact prime_38653
  · exact prime_76519
  · exact prime_89519
  · exact prime_90289
  · exact prime_105691
  · exact prime_125777
  · exact prime_126517
  · exact prime_451771
  · exact prime_968147
  · exact prime_2325203
  · exact prime_49997509

private def isPrimeAny (q : ℕ) : Bool :=
  (decide (q ≤ 10000) && isPrime10000 q) || bigPrimes.any (· == q)

private lemma isPrimeAny_sound {q : ℕ} (h : isPrimeAny q = true) : q.Prime := by
  simp only [isPrimeAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨hle, hp⟩ | ⟨r, hr, rfl⟩
  · exact isPrime10000_sound hle hp
  · exact bigPrimes_sound hr

private def checkOne (n k : ℕ) : Bool :=
  decide (0 < k) && decide (k < n) && decide (k < 90) &&
  isPrimeAny (n + partTable[k]!)

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n0, k :: rest => checkOne n0 k && checkChunk (n0 + 1) rest

private lemma checkChunk_get {n0 : ℕ} :
    ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length),
      checkChunk n0 L = true → checkOne (n0 + i) L[i] = true
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by
      simp only [checkChunk, Bool.and_eq_true] at h
      simpa using h.1
  | _ :: rest, i + 1, hi, h => by
      simp only [checkChunk, Bool.and_eq_true] at h
      have ih := checkChunk_get rest i (by simpa using hi) h.2
      have heq : n0 + 1 + i = n0 + (i + 1) := by omega
      simpa [heq] using ih

private lemma solve_chunk (n0 : ℕ) (L : List ℕ) (hok : checkChunk n0 L = true)
    (i : ℕ) (hi : i < L.length) {n : ℕ} (hn : n0 + i = n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n + OMA.S_oeis_a240545.p k).Prime := by
  have h1 := checkChunk_get L i hi hok
  rw [hn] at h1
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨hk0, hkn⟩, hk90⟩, hpr⟩ := h1
  let k := L[i]
  have hlt : k < partTable.length := by rw [partTable_len]; exact hk90
  have hval : partTable[k]! = OMA.S_oeis_a240545.p k := by
    rw [getElem!_pos partTable k hlt]
    exact partTable_sound hk90
  rw [hval] at hpr
  exact ⟨k, hk0, hkn, isPrimeAny_sound hpr⟩

private def ch0 : List ℕ := [3, 2, 1, 2, 1, 9, 3, 2, 1, 2, 1, 8, 3, 2, 1, 9, 4, 8, 3, 2, 1, 2, 1, 8, 4, 11, 3, 2, 1, 8, 3, 2, 1, 2, 1, 9, 3, 2, 1, 10, 4, 8, 3, 2, 1, 9, 4, 10, 3, 2, 1, 2, 1, 8, 4, 15, 3, 2, 1, 8, 3, 2, 1, 2, 1, 9, 4, 8, 3, 2, 1, 8, 3, 2, 1, 9, 4, 8, 3, 2, 1, 10, 5, 8, 4, 11, 3, 2, 1, 9, 3, 2, 1, 2, 1, 19, 3, 2, 1, 2, 1, 8, 3, 2, 1, 26, 12, 8, 6, 8, 16, 9, 5, 9, 4, 11, 3, 2, 1, 8, 3, 2, 1, 10, 4, 9, 3, 2]
private lemma ok0 : checkChunk 8 ch0 = true := by decide
private lemma len0 : ch0.length = 128 := by decide
private def ch1 : List ℕ := [1, 2, 1, 10, 6, 8, 5, 9, 4, 8, 3, 2, 1, 2, 1, 8, 4, 19, 3, 2, 1, 8, 4, 8, 3, 2, 1, 9, 3, 2, 1, 9, 4, 8, 3, 2, 1, 11, 4, 8, 3, 2, 1, 2, 1, 9, 6, 11, 5, 10, 4, 10, 3, 2, 1, 2, 1, 9, 3, 2, 1, 2, 1, 9, 6, 8, 14, 9, 5, 8, 4, 8, 3, 2, 1, 8, 6, 11, 7, 10, 5, 8, 4, 8, 3, 2, 1, 26, 3, 2, 1, 2, 1, 8, 3, 2, 1, 9, 4, 8, 3, 2, 1, 2, 1, 8, 7, 15, 5, 15, 4, 8, 3, 2, 1, 9, 4, 9, 3, 2, 1, 11, 4, 8, 3, 2, 1, 9]
private lemma ok1 : checkChunk 136 ch1 = true := by decide
private lemma len1 : ch1.length = 128 := by decide
private def ch2 : List ℕ := [4, 10, 3, 2, 1, 2, 1, 8, 4, 15, 3, 2, 1, 9, 3, 2, 1, 2, 1, 9, 14, 8, 5, 9, 4, 8, 3, 2, 1, 11, 23, 8, 6, 11, 7, 21, 5, 9, 4, 11, 3, 2, 1, 9, 3, 2, 1, 2, 1, 26, 3, 2, 1, 9, 13, 9, 6, 19, 7, 9, 5, 8, 4, 8, 3, 2, 1, 8, 4, 11, 3, 2, 1, 8, 6, 19, 5, 10, 4, 9, 3, 2, 1, 2, 1, 9, 3, 2, 1, 9, 4, 10, 3, 2, 1, 9, 5, 8, 4, 11, 3, 2, 1, 8, 4, 19, 3, 2, 1, 19, 4, 8, 3, 2, 1, 8, 3, 2, 1, 11, 4, 45, 3, 2, 1, 9, 5, 9]
private lemma ok2 : checkChunk 264 ch2 = true := by decide
private lemma len2 : ch2.length = 128 := by decide
private def ch3 : List ℕ := [4, 11, 3, 2, 1, 8, 3, 2, 1, 9, 5, 9, 4, 11, 3, 2, 1, 8, 6, 8, 5, 9, 4, 10, 3, 2, 1, 2, 1, 8, 6, 11, 5, 10, 4, 8, 3, 2, 1, 2, 1, 9, 4, 8, 3, 2, 1, 8, 3, 2, 1, 11, 4, 8, 3, 2, 1, 9, 5, 19, 4, 11, 3, 2, 1, 8, 3, 2, 1, 2, 1, 19, 3, 2, 1, 10, 6, 8, 12, 15, 5, 9, 4, 30, 3, 2, 1, 9, 5, 8, 4, 15, 3, 2, 1, 8, 3, 2, 1, 9, 5, 9, 4, 55, 3, 2, 1, 8, 3, 2, 1, 26, 4, 10, 3, 2, 1, 21, 6, 9, 6, 11, 5, 10, 4, 9, 3, 2]
private lemma ok3 : checkChunk 392 ch3 = true := by decide
private lemma len3 : ch3.length = 128 := by decide
private def ch4 : List ℕ := [1, 2, 1, 19, 12, 8, 7, 9, 23, 10, 6, 11, 7, 9, 5, 8, 4, 11, 3, 2, 1, 8, 4, 11, 3, 2, 1, 8, 7, 8, 5, 10, 4, 28, 3, 2, 1, 9, 4, 10, 3, 2, 1, 9, 4, 8, 3, 2, 1, 2, 1, 8, 4, 19, 3, 2, 1, 8, 7, 8, 5, 15, 4, 9, 3, 2, 1, 9, 4, 9, 3, 2, 1, 15, 4, 8, 3, 2, 1, 2, 1, 9, 4, 11, 3, 2, 1, 19, 4, 8, 3, 2, 1, 9, 3, 2, 1, 2, 1, 8, 6, 8, 14, 9, 5, 8, 4, 11, 3, 2, 1, 8, 6, 15, 5, 10, 4, 8, 3, 2, 1, 2, 1, 9, 3, 2, 1, 9]
private lemma ok4 : checkChunk 520 ch4 = true := by decide
private lemma len4 : ch4.length = 128 := by decide
private def ch5 : List ℕ := [4, 10, 3, 2, 1, 9, 4, 8, 3, 2, 1, 2, 1, 8, 6, 11, 18, 22, 5, 10, 4, 8, 3, 2, 1, 19, 3, 2, 1, 10, 4, 8, 3, 2, 1, 11, 5, 10, 4, 8, 3, 2, 1, 10, 12, 34, 5, 11, 4, 8, 3, 2, 1, 10, 5, 9, 4, 8, 3, 2, 1, 9, 12, 8, 5, 9, 4, 10, 3, 2, 1, 10, 5, 8, 4, 19, 3, 2, 1, 9, 4, 8, 3, 2, 1, 19, 4, 8, 3, 2, 1, 8, 3, 2, 1, 9, 5, 10, 4, 8, 3, 2, 1, 8, 4, 11, 3, 2, 1, 9, 3, 2, 1, 15, 5, 28, 4, 8, 3, 2, 1, 10, 3, 2, 1, 11, 23, 8]
private lemma ok5 : checkChunk 648 ch5 = true := by decide
private lemma len5 : ch5.length = 128 := by decide
private def ch6 : List ℕ := [6, 15, 16, 9, 5, 9, 4, 11, 3, 2, 1, 8, 16, 8, 5, 9, 4, 9, 3, 2, 1, 9, 6, 8, 6, 8, 5, 11, 4, 8, 3, 2, 1, 2, 1, 10, 6, 19, 5, 10, 4, 8, 3, 2, 1, 2, 1, 9, 3, 2, 1, 2, 1, 9, 12, 8, 5, 9, 4, 8, 3, 2, 1, 10, 13, 8, 6, 15, 7, 10, 5, 9, 4, 28, 3, 2, 1, 9, 3, 2, 1, 2, 1, 8, 3, 2, 1, 11, 12, 8, 6, 27, 7, 10, 5, 19, 4, 11, 3, 2, 1, 9, 3, 2, 1, 2, 1, 19, 3, 2, 1, 10, 23, 8, 12, 11, 7, 15, 12, 10, 6, 8, 14, 9, 5, 21, 4, 25]
private lemma ok6 : checkChunk 776 ch6 = true := by decide
private lemma len6 : ch6.length = 128 := by decide
private def ch7 : List ℕ := [3, 2, 1, 8, 3, 2, 1, 9, 5, 27, 4, 8, 3, 2, 1, 8, 12, 11, 5, 9, 4, 8, 3, 2, 1, 10, 5, 8, 4, 15, 3, 2, 1, 9, 3, 2, 1, 9, 4, 19, 3, 2, 1, 9, 4, 8, 3, 2, 1, 9, 12, 8, 6, 11, 14, 25, 5, 8, 4, 11, 3, 2, 1, 9, 3, 2, 1, 10, 4, 28, 3, 2, 1, 10, 4, 9, 3, 2, 1, 9, 5, 21, 4, 8, 3, 2, 1, 8, 4, 11, 3, 2, 1, 8, 6, 8, 16, 9, 5, 9, 4, 11, 3, 2, 1, 8, 3, 2, 1, 11, 4, 22, 3, 2, 1, 2, 1, 9, 6, 47, 5, 15, 4, 8, 3, 2, 1, 2]
private lemma ok7 : checkChunk 904 ch7 = true := by decide
private lemma len7 : ch7.length = 128 := by decide
private def ch8 : List ℕ := [1, 9, 4, 11, 3, 2, 1, 8, 6, 8, 5, 25, 4, 10, 3, 2, 1, 2, 1, 10, 6, 11, 5, 10, 4, 9, 3, 2, 1, 2, 1, 9, 4, 8, 3, 2, 1, 8, 13, 8, 7, 9, 12, 8, 6, 19, 7, 9, 5, 8, 4, 15, 3, 2, 1, 8, 3, 2, 1, 2, 1, 9, 3, 2, 1, 11, 4, 9, 3, 2, 1, 15, 4, 26, 3, 2, 1, 10, 5, 10, 4, 15, 3, 2, 1, 19, 4, 19, 3, 2, 1, 9, 4, 11, 3, 2, 1, 8, 13, 8, 17, 9, 23, 22, 7, 11, 7, 10, 6, 8, 6, 15, 5, 10, 4, 19, 3, 2, 1, 2, 1, 28, 12, 45, 5, 9, 4, 8]
private lemma ok8 : checkChunk 1032 ch8 = true := by decide
private lemma len8 : ch8.length = 128 := by decide
private def ch9 : List ℕ := [3, 2, 1, 9, 5, 8, 4, 11, 3, 2, 1, 8, 7, 11, 5, 10, 4, 19, 3, 2, 1, 10, 4, 9, 3, 2, 1, 9, 4, 10, 3, 2, 1, 9, 5, 8, 4, 15, 3, 2, 1, 8, 6, 11, 20, 15, 5, 8, 4, 8, 3, 2, 1, 28, 3, 2, 1, 10, 4, 9, 3, 2, 1, 11, 4, 21, 3, 2, 1, 2, 1, 19, 4, 11, 3, 2, 1, 8, 6, 28, 16, 10, 5, 19, 4, 11, 3, 2, 1, 9, 12, 11, 5, 9, 4, 8, 3, 2, 1, 9, 13, 8, 7, 11, 7, 10, 6, 8, 6, 8, 5, 9, 4, 9, 3, 2, 1, 2, 1, 8, 3, 2, 1, 15, 4, 8, 3, 2]
private lemma ok9 : checkChunk 1160 ch9 = true := by decide
private lemma len9 : ch9.length = 128 := by decide
private def ch10 : List ℕ := [1, 2, 1, 9, 4, 19, 3, 2, 1, 8, 3, 2, 1, 2, 1, 26, 3, 2, 1, 15, 6, 22, 6, 11, 5, 15, 4, 40, 3, 2, 1, 2, 1, 19, 4, 15, 3, 2, 1, 27, 13, 27, 17, 9, 12, 19, 24, 15, 14, 9, 13, 8, 16, 19, 24, 9, 44, 8, 7, 15, 14, 21, 6, 8, 7, 11, 5, 15, 4, 10, 3, 2, 1, 21, 4, 27, 3, 2, 1, 10, 4, 9, 3, 2, 1, 11, 5, 22, 4, 8, 3, 2, 1, 10, 12, 11, 7, 10, 13, 8, 6, 19, 16, 10, 5, 9, 4, 11, 3, 2, 1, 9, 17, 8, 5, 9, 4, 8, 3, 2, 1, 9, 12, 8, 6, 25, 7, 11]
private lemma ok10 : checkChunk 1288 ch10 = true := by decide
private lemma len10 : ch10.length = 128 := by decide
private def ch11 : List ℕ := [5, 8, 4, 34, 3, 2, 1, 9, 3, 2, 1, 2, 1, 8, 3, 2, 1, 11, 4, 22, 3, 2, 1, 10, 5, 9, 4, 11, 3, 2, 1, 10, 3, 2, 1, 2, 1, 9, 4, 11, 3, 2, 1, 8, 6, 8, 14, 9, 5, 8, 4, 8, 3, 2, 1, 8, 6, 27, 5, 11, 4, 8, 3, 2, 1, 2, 1, 19, 3, 2, 1, 2, 1, 8, 3, 2, 1, 9, 4, 21, 3, 2, 1, 25, 6, 8, 12, 11, 5, 21, 4, 10, 3, 2, 1, 10, 6, 9, 17, 11, 5, 10, 4, 9, 3, 2, 1, 9, 5, 10, 4, 8, 3, 2, 1, 8, 6, 15, 7, 31, 5, 8, 4, 19, 3, 2, 1, 28]
private lemma ok11 : checkChunk 1416 ch11 = true := by decide
private lemma len11 : ch11.length = 128 := by decide
private def ch12 : List ℕ := [4, 8, 3, 2, 1, 8, 3, 2, 1, 9, 4, 10, 3, 2, 1, 10, 5, 8, 4, 11, 3, 2, 1, 9, 3, 2, 1, 9, 5, 19, 4, 8, 3, 2, 1, 8, 3, 2, 1, 9, 89, 8, 6, 8, 14, 9, 5, 8, 4, 19, 3, 2, 1, 8, 3, 2, 1, 11, 4, 30, 3, 2, 1, 2, 1, 19, 3, 2, 1, 11, 4, 8, 3, 2, 1, 2, 1, 10, 4, 19, 3, 2, 1, 9, 24, 27, 5, 21, 4, 9, 3, 2, 1, 9, 29, 9, 13, 8, 7, 11, 12, 8, 6, 8, 7, 21, 5, 10, 4, 11, 3, 2, 1, 10, 4, 25, 3, 2, 1, 9, 3, 2, 1, 2, 1, 9, 12, 8]
private lemma ok12 : checkChunk 1544 ch12 = true := by decide
private lemma len12 : ch12.length = 128 := by decide
private def ch13 : List ℕ := [23, 25, 37, 8, 12, 8, 7, 9, 60, 10, 6, 66, 7, 11, 5, 8, 4, 19, 3, 2, 1, 9, 3, 2, 1, 2, 1, 8, 12, 8, 5, 9, 4, 10, 3, 2, 1, 22, 6, 8, 6, 15, 5, 25, 4, 9, 3, 2, 1, 2, 1, 9, 12, 8, 5, 11, 4, 9, 3, 2, 1, 11, 5, 10, 4, 8, 3, 2, 1, 10, 4, 25, 3, 2, 1, 9, 4, 19, 3, 2, 1, 9, 4, 8, 3, 2, 1, 9, 13, 8, 7, 47, 23, 8, 6, 8, 7, 10, 5, 9, 4, 15, 3, 2, 1, 19, 4, 8, 3, 2, 1, 19, 3, 2, 1, 2, 1, 8, 6, 11, 17, 9, 5, 22, 4, 15, 3, 2]
private lemma ok13 : checkChunk 1672 ch13 = true := by decide
private lemma len13 : ch13.length = 128 := by decide
private def ch14 : List ℕ := [1, 8, 12, 15, 5, 10, 4, 19, 3, 2, 1, 11, 6, 28, 14, 11, 5, 9, 4, 10, 3, 2, 1, 11, 5, 8, 4, 15, 3, 2, 1, 9, 7, 11, 17, 10, 6, 9, 14, 8, 5, 9, 4, 9, 3, 2, 1, 9, 13, 8, 6, 8, 7, 15, 5, 8, 4, 8, 3, 2, 1, 19, 4, 15, 3, 2, 1, 8, 3, 2, 1, 2, 1, 28, 3, 2, 1, 2, 1, 8, 16, 19, 5, 9, 4, 8, 3, 2, 1, 10, 6, 8, 7, 11, 5, 11, 4, 21, 3, 2, 1, 9, 4, 9, 3, 2, 1, 10, 4, 8, 3, 2, 1, 15, 23, 21, 7, 11, 7, 9, 6, 9, 6, 11, 5, 22, 4, 8]
private lemma ok14 : checkChunk 1800 ch14 = true := by decide
private lemma len14 : ch14.length = 128 := by decide
private def ch15 : List ℕ := [3, 2, 1, 2, 1, 19, 7, 15, 7, 10, 6, 21, 6, 11, 5, 9, 4, 10, 3, 2, 1, 2, 1, 8, 12, 15, 14, 10, 18, 8, 7, 25, 35, 10, 6, 9, 7, 8, 5, 9, 4, 9, 3, 2, 1, 9, 4, 8, 3, 2, 1, 30, 5, 8, 4, 11, 3, 2, 1, 9, 4, 8, 3, 2, 1, 27, 3, 2, 1, 2, 1, 9, 3]
private lemma ok15 : checkChunk 1928 ch15 = true := by decide
private lemma len15 : ch15.length = 73 := by decide

theorem h1 : OMA.R_oeis_a240545_R1.H1 := by
  intro n h7 h2000
  have hq : (n - 8) / 128 < 16 := by omega
  generalize hk : (n - 8) / 128 = k at hq
  interval_cases k
  · exact solve_chunk 8 ch0 ok0 (n - 8) (by rw [len0]; omega) (by omega)
  · exact solve_chunk 136 ch1 ok1 (n - 136) (by rw [len1]; omega) (by omega)
  · exact solve_chunk 264 ch2 ok2 (n - 264) (by rw [len2]; omega) (by omega)
  · exact solve_chunk 392 ch3 ok3 (n - 392) (by rw [len3]; omega) (by omega)
  · exact solve_chunk 520 ch4 ok4 (n - 520) (by rw [len4]; omega) (by omega)
  · exact solve_chunk 648 ch5 ok5 (n - 648) (by rw [len5]; omega) (by omega)
  · exact solve_chunk 776 ch6 ok6 (n - 776) (by rw [len6]; omega) (by omega)
  · exact solve_chunk 904 ch7 ok7 (n - 904) (by rw [len7]; omega) (by omega)
  · exact solve_chunk 1032 ch8 ok8 (n - 1032) (by rw [len8]; omega) (by omega)
  · exact solve_chunk 1160 ch9 ok9 (n - 1160) (by rw [len9]; omega) (by omega)
  · exact solve_chunk 1288 ch10 ok10 (n - 1288) (by rw [len10]; omega) (by omega)
  · exact solve_chunk 1416 ch11 ok11 (n - 1416) (by rw [len11]; omega) (by omega)
  · exact solve_chunk 1544 ch12 ok12 (n - 1544) (by rw [len12]; omega) (by omega)
  · exact solve_chunk 1672 ch13 ok13 (n - 1672) (by rw [len13]; omega) (by omega)
  · exact solve_chunk 1800 ch14 ok14 (n - 1800) (by rw [len14]; omega) (by omega)
  · exact solve_chunk 1928 ch15 ok15 (n - 1928) (by rw [len15]; omega) (by omega)

end OeisA240545R1H1

theorem OMA.solution : OMA.R_oeis_a240545_R1.H1 := OeisA240545R1H1.h1
