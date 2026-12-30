import QG.Scalar.BlackHoles.Evaporation.Observations.SortedUnclippedFrequency
import QG.Scalar.BlackHoles.Evaporation.Observations.SelectionMoments

/-! On a fixed stationary history the actual scalar nonterminal frequency
has zero diagonal expectation. The selection and reaching steps use the
same bounded test on the physical right leg. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate ComplexOrder ENNReal
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Bin Mesh spacing)
open QG.Canonical QG.Canonical.BH.IdleLaw QG.Boson QG.Recognition

namespace QG.Scalar.Evaporation.SortedNonterminalMean

open SortedNewPrice SortedCenteredFrequency SortedUnclippedFrequency
open private lineGridWave_eq lineSector_mem lineSector_smul lineSector_sum lineSector_congr
  sectorInner_finset_sum_left sectorInner_finset_sum_right card_list_positions
  physicalPair_smul_left physicalPair_smul_right physicalPair_sum_left physicalPair_sum_right
  from QG.Scalar.BlackHoles.Evaporation.Observations.SortedCenteredFrequency
open private occupationSector occupationVector occupationVector_wave occupationVector_other
  bandList bandList_coe bandList_positive frequencyRow expandedFrequencyRow physicalRow_eq
  from QG.Scalar.BlackHoles.Evaporation.Observations.SortedHistoryBands

variable {a : IdleLaw.Setting} (d : Mesh a)

private def modeCount {n : ℕ} (p : Fin n → Bin) (t : Fin n → ℤ) (i : Bin) (k : ℤ) : ℕ :=
  ∑ j, if p j = i ∧ t j = k then 1 else 0

private theorem modeCount_perm {n : ℕ} (p : Fin n → Bin) (t : Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) (i : Bin) (k : ℤ) :
    modeCount (p ∘ π) (t ∘ π) i k = modeCount p t i k :=
  Equiv.sum_comp π (fun j => if p j = i ∧ t j = k then 1 else 0)

private theorem centeredProduct_of_modeCount (c : Constants) (H : Harmonics) (hs : 0 < spacing a)
    (lines : Finset ℕ) {n : ℕ} (p q : Fin n → Bin) (t u : Fin n → ℤ)
    (hp : ∀ j, 0 < (p j).2) (hq : ∀ j, 0 < (q j).2)
    (hcount : ∀ i, i.2 ∈ lines → ∀ k, modeCount p t i k = modeCount q u i k) :
    sectorInner (productSector (fun j => IdleLaw.wave c H d (p j) (t j)))
      (lineSector d c lines (productSector (fun j => IdleLaw.wave c H d (q j) (u j)))) = 0 := by
  rw [centeredProduct_pair d c H hs lines p q t u hp hq]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hqj : (q j).2 ∈ lines
  · by_cases hmatch : ∀ k, k ≠ j → p k = q k ∧ t k = u k
    · apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [Function.update_self, lineGridWave_eq d c H hs, ite_eq_left hqj]
      apply centeredGridPair_zero d c H hs _ _ (hp j) (hq j)
      right
      have he := hcount (q j) hqj (u j)
      unfold modeCount at he
      have hrest :
          (∑ k ∈ Finset.univ.erase j, if p k = q j ∧ t k = u j then (1 : ℕ) else 0) =
            ∑ k ∈ Finset.univ.erase j, if q k = q j ∧ u k = u j then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [(hmatch k (Finset.mem_erase.mp hk).1).1, (hmatch k (Finset.mem_erase.mp hk).1).2]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ j), hrest] at he
      have hj : p j = q j ∧ t j = u j := by simpa using (Nat.add_left_cancel he)
      exact hj.2
    · push Not at hmatch
      obtain ⟨k, hkj, hk⟩ := hmatch
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      rw [Function.update_of_ne hkj, QG.Scalar.Microscopic.visitWave_orthonormal d hs c H _ _ (hp k) (hq k)]
      exact ite_eq_right fun hh => hk hh.1 hh.2
  · apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Function.update_self, lineGridWave_eq d c H hs, ite_eq_right hqj]
    simp [pairAmp]

private theorem centeredOccupation_of_modeCount (c : Constants) (H : Harmonics)
    (hs : 0 < spacing a) (lines : Finset ℕ) {n : ℕ} (p q : Fin n → Bin) (t u : Fin n → ℤ)
    (hp : ∀ j, 0 < (p j).2) (hq : ∀ j, 0 < (q j).2)
    (hcount : ∀ i, i.2 ∈ lines → ∀ k, modeCount p t i k = modeCount q u i k) :
    sectorInner (occupationSector (fun j => IdleLaw.wave c H d (p j) (t j)))
      (lineSector d c lines (occupationSector (fun j => IdleLaw.wave c H d (q j) (u j)))) = 0 := by
  let f := fun j => IdleLaw.wave c H d (p j) (t j)
  let g := fun j => IdleLaw.wave c H d (q j) (u j)
  have hf (π : Equiv.Perm (Fin n)) :=
    product_mem (f := f ∘ π) (fun j => QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hp (π j)) _)
  have hg (π : Equiv.Perm (Fin n)) :=
    lineSector_mem d c hs lines (product_mem (f := g ∘ π)
      (fun j => QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hq (π j)) _))
  have hzero (π ρ : Equiv.Perm (Fin n)) :
      sectorInner (productSector (f ∘ π)) (lineSector d c lines (productSector (g ∘ ρ))) = 0 := by
    apply centeredProduct_of_modeCount d c H hs lines (p ∘ π) (q ∘ ρ) (t ∘ π) (u ∘ ρ)
      (fun j => hp (π j)) (fun j => hq (ρ j))
    intro i hi k
    rw [modeCount_perm, modeCount_perm, hcount i hi k]
  change sectorInner (occupationSector f) (lineSector d c lines (occupationSector g)) = 0
  rw [occupationSector, occupationSector, lineSector_smul, lineSector_sum, sector_smul_left,
    sector_smul_right, sectorInner_finset_sum_left]
  · have hz (π : Equiv.Perm (Fin n)) :
        sectorInner (productSector (f ∘ π)) (∑ ρ : Equiv.Perm (Fin n),
          lineSector d c lines (productSector (g ∘ ρ))) = 0 := by
      rw [sectorInner_finset_sum_right _ _ _ (hf π) (fun ρ _ => hg ρ)]
      exact Finset.sum_eq_zero fun ρ _ => hzero π ρ
    simp only [hz, Finset.sum_const_zero, mul_zero]
  · exact fun π _ => hf π
  · intro i
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n))) fun ρ _ => hg ρ i)

private theorem physicalOccupation_of_modeCount {c : Constants} (x : Realized c) (H : Harmonics)
    (hs : 0 < spacing a) (lines : Finset ℕ) {l m n : ℕ} (p : Fin l → Bin) (q : Fin m → Bin)
    (t : Fin l → ℤ) (u : Fin m → ℤ) (hp : ∀ i, 0 < (p i).2) (hq : ∀ i, 0 < (q i).2)
    (hcount : ∀ i, i.2 ∈ lines → ∀ k, modeCount p t i k = modeCount q u i k) :
    physicalLinePair d x lines n
      (occupationVector x (fun i => QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hp i) (t i)))
      (occupationVector x (fun i => QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hq i) (u i))) = 0 := by
  unfold physicalLinePair
  have hVp (i : Fin l) := QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hp i) (t i)
  have hVq (i : Fin m) := QG.Scalar.Microscopic.visitWave_valid d hs c H _ (hq i) (u i)
  by_cases hl : l = n
  · subst l
    by_cases hm : m = n
    · subst m
      rw [sectorInner_congr (occupationVector_wave hVp)
        (lineSector_congr d c lines (occupationVector_wave hVq))]
      exact centeredOccupation_of_modeCount d c H hs lines p q t u hp hq hcount
    · rw [sectorInner_congr EventuallyEq.rfl
        (lineSector_congr d c lines (occupationVector_other hVq (Ne.symm hm)))]
      simp [lineSector, sectorInner]
  · rw [sectorInner_congr (occupationVector_other hVp (Ne.symm hl)) EventuallyEq.rfl]
    simp [sectorInner]

section History

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {T : Table B} (s : Live B)

private abbrev RecordAt := Record (s := s) (T.atKey s)

private theorem history_modeCount (U : RecordAt (T := T) s) (b : ℕ) {ν : IdleLaw.Word}
    (hν : ν ∈ (T.atKey s).ports.usedWords) (i : Bin) (hi : i.2 ∉ (T.atKey s).ports.lines) (k : ℤ) :
    modeCount (fun j => ((bandList (T := T) s U ν).get j).2)
        (fun j => -(((bandList (T := T) s U ν).get j).1.getD b : ℤ)) i k =
      (((∑ l ∈ Finset.range (T.atKey s).noSlots,
          (U.emitted l).toMultiset.map (fun j => ((some l, j) : BandLabel))) : Multiset BandLabel).filter
            (fun q => q.2 = i ∧ -(q.1.getD b : ℤ) = k)).card := by
  let P (q : BandLabel) := q.2 = i ∧ -(q.1.getD b : ℤ) = k
  have he : modeCount (fun j => ((bandList (T := T) s U ν).get j).2)
        (fun j => -(((bandList (T := T) s U ν).get j).1.getD b : ℤ)) i k =
      (((bandList (T := T) s U ν : List BandLabel) : Multiset BandLabel).filter P).card := by
    rw [← card_list_positions P, Finset.card_filter]
    rfl
  rw [he, bandList_coe, historyBands, Multiset.filter_add]
  have hz : ((ν.toMultiset.map (fun j => ((none, j) : BandLabel))).filter P) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro q hq
    obtain ⟨hq, hP⟩ := Multiset.mem_filter.mp hq
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hq
    change j = i ∧ _ at hP
    exact hi (hP.1 ▸ ((T.atKey s).ports.usedLines ν hν j ((Finsupp.mem_toMultiset _ _).mp hj)))
  rw [hz, add_zero]

private theorem frequencyRows_diagonal (U : RecordAt (T := T) s) (b : ℕ)
    (hU : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots U.emitted)
    (lines : Finset ℕ) (hlines : Disjoint lines (T.atKey s).ports.lines)
    (n : ℕ) (ν τ : IdleLaw.Word) :
    physicalLinePair (T.atKey s).d x lines n (frequencyRow s U b hU ν) (frequencyRow s U b hU τ) = 0 := by
  by_cases hν : ν ∈ (T.atKey s).ports.usedWords
  · by_cases hτ : τ ∈ (T.atKey s).ports.usedWords
    · rw [frequencyRow, dite_eq_left hν, frequencyRow, dite_eq_left hτ,
        physicalPair_smul_left, physicalPair_smul_right]
      have hz := physicalOccupation_of_modeCount (T.atKey s).d x B.H (T.atKey s).ports.spacingPositive
        lines (n := n) (fun j => ((bandList (T := T) s U ν).get j).2) (fun j => ((bandList (T := T) s U τ).get j).2)
        (fun j => -(((bandList (T := T) s U ν).get j).1.getD b : ℤ))
        (fun j => -(((bandList (T := T) s U τ).get j).1.getD b : ℤ))
        (bandList_positive s U hU hν) (bandList_positive s U hU hτ)
        (fun i hi k => by
          have hnot : i.2 ∉ (T.atKey s).ports.lines := fun h => Finset.disjoint_left.mp hlines hi h
          rw [history_modeCount s U b hν i hnot k, history_modeCount s U b hτ i hnot k])
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ hz)
    · have he : frequencyRow s U b hU τ = 0 := by rw [frequencyRow, dite_eq_right hτ]
      rw [he]
      simpa only [zero_smul, zero_mul] using
        physicalPair_smul_right (T.atKey s).d x lines n 0 (frequencyRow s U b hU ν) 0
  · have he : frequencyRow s U b hU ν = 0 := by rw [frequencyRow, dite_eq_right hν]
    rw [he]
    simpa only [zero_smul, map_zero, zero_mul] using
      physicalPair_smul_left (T.atKey s).d x lines n 0 0 (frequencyRow s U b hU τ)

/-- Every centered band test away from the partner vanishes on the matrix
of a fixed ordinary history at its fixed crossing, even between different
signed partner frame rows. -/
theorem history_linePair_diagonal (U : RecordAt (T := T) s) {b : ℕ} (hb : b < (T.atKey s).noSlots)
    (hU : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots U.emitted)
    (lines : Finset ℕ) (hlines : Disjoint lines (T.atKey s).ports.lines)
    (n : ℕ) (j k : (T.atKey s).partnerFrame.Index) :
    physicalLinePair (T.atKey s).d x lines n
      ((T.atKey s).history.vector (T.atKey s).noSlots U.emitted b j)
      ((T.atKey s).history.vector (T.atKey s).noSlots U.emitted b k) = 0 := by
  have hs := (T.atKey s).ports.spacingPositive
  rw [physicalRow_eq s U hb hU j, physicalRow_eq s U hb hU k]
  unfold expandedFrequencyRow Finsupp.sum
  rw [physicalPair_sum_left _ x hs]
  apply Finset.sum_eq_zero
  intro ν _
  rw [physicalPair_sum_right _ x hs]
  apply Finset.sum_eq_zero
  intro τ _
  have hzero := frequencyRows_diagonal s U b hU lines hlines n
  cases j.2.1 <;> cases k.2.1 <;>
    simp [physicalPair_smul_left, physicalPair_smul_right, physicalPair_sum_left _ x hs,
      physicalPair_sum_right _ x hs, hzero]


private def nonterminalLines (E : Exit (T.atKey s)) (U : RecordAt (T := T) s) : Finset ℕ :=
  ((Finset.range (T.atKey s).noSlots).biUnion fun b => (U.emitted b).support.image Prod.snd) \
    ((T.atKey s).ports.lines ∪ E.bands.lines)

private theorem mem_bands_iff_of_port (lines : Finset ℕ) {l : ℕ} {e : ℝ}
    (he : e ∈ PartnerPorts.portBand (T.atKey s).d l) :
    e ∈ ExitBands.bands (T.atKey s).d lines ↔ l ∈ lines := by
  simp only [ExitBands.bands, mem_iUnion]
  constructor
  · rintro ⟨k, hk, hf⟩
    by_cases hkl : l = k
    · rwa [hkl]
    · exact (Set.disjoint_left.mp
        (idlePortBand_disjoint (T.atKey s).d (T.atKey s).ports.spacingPositive hkl) he hf).elim
  · exact fun hl => ⟨l, hl, he⟩

private theorem nonterminalWeight_eq_of_occupied (E : Exit (T.atKey s)) (U : RecordAt (T := T) s)
    {ν : IdleLaw.Word} (hν : ν ∈ (T.atKey s).ports.usedWords)
    {q : BandLabel} (hq : q ∈ historyBands s U ν)
    {k : Space3} (he : frequency c k ∈ PartnerPorts.portBand (T.atKey s).d q.2.2) :
    nonterminalWeight s E k = lineWeight (T.atKey s).d c (nonterminalLines s E U) k := by
  rw [nonterminalWeight, lineWeight, mem_bands_iff_of_port s _ he, mem_bands_iff_of_port s _ he]
  by_cases hx : q.2.2 ∈ (T.atKey s).ports.lines ∪ E.bands.lines
  · have hn : q.2.2 ∉ nonterminalLines s E U := fun h => (Finset.mem_sdiff.mp h).2 hx
    simp [hx, hn]
  · have hlines : q.2.2 ∈ nonterminalLines s E U := by
      refine Finset.mem_sdiff.mpr ⟨?_, hx⟩
      rw [historyBands, Multiset.mem_add, Multiset.mem_sum] at hq
      rcases hq with ⟨b, hb, hq⟩ | hq
      · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hq
        exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr
          ⟨i, (Finsupp.mem_toMultiset _ _).mp hi, rfl⟩⟩
      · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hq
        exact (hx (Finset.mem_union_left _ ((T.atKey s).ports.usedLines ν hν i
          ((Finsupp.mem_toMultiset _ _).mp hi)))).elim
    simp [hx, hlines]

/-- The bounded physical nonterminal test has zero matrix throughout a
fixed count history and crossing, including all angular and sign rows. -/
theorem count_nonterminal_diagonal (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (counts : SortedCountCoverage.CountFamily T) (l : Fin (counts s).n)
    {b : ℕ} (hb : b < (T.atKey s).noSlots)
    (hc : PartnerWalk.crossing s.val (((counts s).result l).m b) (((counts s).result l).m (b + 1)))
    (hcap : entryPrice s T + entryPrice s T / 2 ≤ R ^ 5)
    (j k : (T.atKey s).partnerFrame.Index) :
    let M := T.atKey s
    let U := (counts s).result l
    ⟪M.history.vector M.noSlots U.emitted b j,
      nonterminalOp s R E (M.history.vector M.noSlots U.emitted b k)⟫_ℂ = 0 := by
  dsimp only
  let M := T.atKey s
  let U := (counts s).result l
  let v := M.history.vector M.noSlots U.emitted b j
  let z := M.history.vector M.noSlots U.emitted b k
  let lines := nonterminalLines s E U
  have hdis : Disjoint lines M.ports.lines := by
    rw [Finset.disjoint_left]
    intro i hi hp
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hp)
  have hfix := countWindow_half_price s counts l b hb hc k
  have hassign := SortedHistoryBands.countBandAssignments s counts l b hb hc k
  change ⟪v, nonterminalOp s R E z⟫_ℂ = 0
  rw [← (x.F.inner v (nonterminalOp s R E z)).tsum_eq]
  refine (tsum_congr (g := fun _ => (0 : ℂ)) (fun n => ?_)).trans tsum_zero
  have hwave : x.F.wave n (nonterminalOp s R E z) =ᵐ[volume]
      lineSector M.d c lines (x.F.wave n z) := by
    filter_upwards [nonterminalOp_wave s E hR z _ hfix hcap n, hassign n] with p hp ha
    funext σ
    rw [hp σ]
    by_cases hz : x.F.wave n z p σ = 0
    · simp [lineSector, hz]
    · obtain ⟨ν, hν, labels, hl, he⟩ := ha σ hz
      change _ * x.F.wave n z p σ = _ * x.F.wave n z p σ
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg Complex.ofReal (nonterminalWeight_eq_of_occupied s E U hν
        (hl ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)) (he i))
  rw [sectorInner_congr EventuallyEq.rfl hwave]
  exact history_linePair_diagonal s U hb ((counts s).packet l).1 lines hdis n j k


open SortedSectionClock (Section)
open private sectionPull signedCut signedCut_bb shellWeightOp from QG.Scalar.BlackHoles.Evaporation.Observations.SortedUnclippedFrequency

/-- A diagonal history can retain arbitrary correlated old sections and
the full angular and sign matrix within that physical count history. -/
theorem count_section_nonterminal_diagonal (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (counts : SortedCountCoverage.CountFamily T) (l : Fin (counts s).n)
    {b : ℕ} (hb : b < (T.atKey s).noSlots)
    (hc : PartnerWalk.crossing s.val (((counts s).result l).m b) (((counts s).result l).m (b + 1)))
    (hcap : entryPrice s T + entryPrice s T / 2 ≤ R ^ 5)
    (u : Section T s)
    (old : (T.atKey s).partnerFrame.Index → Four × Mat3 × PartnerFrame.Signs →
      x.H.E)
    (hu : u =ᵐ[terminalMeasure (T.atKey s).frame.μ] fun p =>
      ∑ j, (T.atKey s).join.joint.pair (old j p)
        ((T.atKey s).history.vector (T.atKey s).noSlots ((counts s).result l).emitted b j)) :
    nonterminalMean R s E u = 0 := by
  let M := T.atKey s
  let A := M.join.joint.right.pull (nonterminalOp s R E)
  let Q := sectionPull (T := T) s (nonterminalOp s R E)
  change (⟪u,Q u⟫_ℂ).re = 0
  rw [L2.inner_def]
  have hz : (∫ p, ⟪u p, (Q u) p⟫_ℂ ∂terminalMeasure M.frame.μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hu, A.coeFn_compLpL u] with p hp hQ
    change (Q u) p = A (u p) at hQ
    rw [hQ, hp, map_sum, sum_inner]
    apply Finset.sum_eq_zero
    intro j _
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [M.join.joint.second, M.join.joint.inner,
      count_nonterminal_diagonal s R E hR counts l hb hc hcap j k, mul_zero]
  rw [hz, Complex.zero_re]

/-- The exact physical signed-frequency ceiling supplies a uniform
bound on the scalar test before the mixer is drawn. -/
theorem nonterminalOp_norm (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R) :
    ‖nonterminalOp s R E‖ ≤ R ^ 5 := by
  unfold nonterminalOp shellWeightOp
  refine boundedNorm _ (signedCut_bb (R ^ 5) (pow_nonneg hR 5)) (pow_nonneg hR 5) fun y => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self (pow_nonneg hR 5)) (min_le_left _ _)⟩

private theorem sectionPull_nonterminal_norm (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (u : Section T s) :
    ‖sectionPull s (nonterminalOp s R E) u‖ ≤ R ^ 5 * ‖u‖ := by
  let A := (T.atKey s).join.joint.right.pull (nonterminalOp s R E)
  have hA : ‖A‖ ≤ R ^ 5 :=
    (QG.Witness.pullNorm (T.atKey s).join.joint.right.toOperation _).trans (nonterminalOp_norm s R E hR)
  exact (A.norm_compLp_le u).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- Undoing conditioning multiplies a unit scalar test by the physical
frequency ceiling and the squared section norm. -/
def conditionalScalar (R : ℝ) (E : Exit (T.atKey s)) (u : Section T s) : ℝ :=
  nonterminalMean R s E u / (R ^ 5 * ‖u‖ ^ 2)

private theorem nonterminalMean_abs (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (u : Section T s) : |nonterminalMean R s E u| ≤ R ^ 5 * ‖u‖ ^ 2 := by
  unfold nonterminalMean
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc
    _ ≤ ‖u‖ * (R ^ 5 * ‖u‖) :=
      mul_le_mul_of_nonneg_left (sectionPull_nonterminal_norm s R E hR u) (norm_nonneg _)
    _ = _ := by ring

/-- The conditional scalar test has absolute bound one, including zero
marginal mass. -/
theorem conditionalScalar_abs (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (u : Section T s) : |conditionalScalar s R E u| ≤ 1 := by
  have hnonneg : 0 ≤ R ^ 5 * ‖u‖ ^ 2 := mul_nonneg (pow_nonneg hR 5) (sq_nonneg _)
  unfold conditionalScalar
  by_cases hz : R ^ 5 * ‖u‖ ^ 2 = 0
  · simp [hz]
  · rw [abs_div, abs_of_nonneg hnonneg]
    exact (div_le_one (lt_of_le_of_ne hnonneg (Ne.symm hz))).mpr (nonterminalMean_abs s R E hR u)

/-- Conditional comparison errors are multiplied by the original
marginal mass without renormalizing the retained family of settings. -/
theorem nonterminalMean_eq_conditionalScalar (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (u : Section T s) :
    nonterminalMean R s E u = (R ^ 5 * ‖u‖ ^ 2) * conditionalScalar s R E u := by
  unfold conditionalScalar
  by_cases hz : R ^ 5 * ‖u‖ ^ 2 = 0
  · have hzero := nonterminalMean_abs s R E hR u
    rw [hz] at hzero ⊢
    simp [abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))]
  · rw [mul_comm, div_mul_cancel₀ _ hz]

/-- The reached-to-ideal substitution costs the usual unnormalized
quadratic form difference for this actual signed test. -/
theorem nonterminalMean_sub (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R) (u v : Section T s) :
    |nonterminalMean R s E u - nonterminalMean R s E v| ≤
      R ^ 5 * ((‖u‖ + ‖v‖) * ‖u - v‖) := by
  let Q := sectionPull (T := T) s (nonterminalOp s R E)
  let z := u - v
  have hQ := sectionPull_nonterminal_norm s R E hR
  change |(⟪u,Q u⟫_ℂ).re - (⟪v,Q v⟫_ℂ).re| ≤ _
  rw [← Complex.sub_re, show ⟪u,Q u⟫_ℂ - ⟪v,Q v⟫_ℂ =
    ⟪z,Q u⟫_ℂ + ⟪v,Q z⟫_ℂ by
      dsimp only [z]
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  calc
    _ ≤ ‖z‖ * (R ^ 5 * ‖u‖) + ‖v‖ * (R ^ 5 * ‖z‖) :=
      add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hQ u) (norm_nonneg _)))
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hQ z) (norm_nonneg _)))
    _ = _ := by change _ = R ^ 5 * ((‖u‖ + ‖v‖) * ‖z‖); ring


/-- A single diagonal term keeps the entire old part and one physical
count history, with its signed partner frame and crossing. -/
def StationaryDiagonal (counts : SortedCountCoverage.CountFamily T) (u : Section T s) : Prop :=
  ∃ (l : Fin (counts s).n) (b : ℕ), b < (T.atKey s).noSlots ∧
    PartnerWalk.crossing s.val (((counts s).result l).m b) (((counts s).result l).m (b + 1)) ∧
    ∃ old : (T.atKey s).partnerFrame.Index → Four × Mat3 × PartnerFrame.Signs → x.H.E,
      u =ᵐ[terminalMeasure (T.atKey s).frame.μ] fun p =>
        ∑ j, (T.atKey s).join.joint.pair (old j p)
          ((T.atKey s).history.vector (T.atKey s).noSlots ((counts s).result l).emitted b j)

theorem conditionalScalar_diagonal (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (counts : SortedCountCoverage.CountFamily T) (hcap : entryPrice s T + entryPrice s T / 2 ≤ R ^ 5)
    {u : Section T s} (hdiag : StationaryDiagonal s counts u) : conditionalScalar s R E u = 0 := by
  obtain ⟨l, b, hb, hc, old, hu⟩ := hdiag
  rw [conditionalScalar, count_section_nonterminal_diagonal s R E hR counts l hb hc hcap u old hu,
    zero_div]

/-- The normalized scalar read of the finite strict-path disagreement uses the full
discrepancy with prefactor one. The weight can include the original conditional old
marginal of each retained path. -/
theorem strictPrefix_nonterminal_test_le
    {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*}
    {start : Level} {dimension : Level → ℕ}
    (D : QG.Scalar.Microscopic.StrictHaarTree Level Edge start)
    (A : ∀ x y, Edge x y → Matrix (Fin (dimension y)) (Fin (dimension x)) ℂ)
    (ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ)
    (keep : Level → Prop) (hfit : D.Substochastic A)
    (N : ℕ) (z : QG.Scalar.Microscopic.MixerTuple dimension) (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (u : D.Node N → Section T s) :
    |∑ a ∈ Finset.univ.filter (fun a => keep (D.level N a)),
      conditionalScalar s R E (u a) * (D.mass A ρ N a z - D.numerical A hfit N a)| ≤
      D.discrepancy A ρ keep hfit N z := by
  simpa only [one_mul] using strictPrefix_test_le D A ρ keep hfit N
    (fun a => conditionalScalar s R E (u a))
    (fun a _ => conditionalScalar_abs s R E hR (u a)) z

/-- The same Haar exceptional-mass bound applies to the unit conditional
scalar test. The physical comparison to the weighted strict paths remains
an explicit input. This bound is for a prescribed test on the common law. -/
theorem strictPrefix_nonterminal_measure_bad_le
    {Level : Type*} [Preorder Level] [Fintype Level] {Edge : Level → Level → Type*}
    {start : Level} {dimension : Level → ℕ}
    (D : QG.Scalar.Microscopic.StrictHaarTree Level Edge start)
    (A : ∀ x y, Edge x y → Matrix (Fin (dimension y)) (Fin (dimension x)) ℂ)
    (ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ)
    (keep : Level → Prop) (hkeep : ∀ ⦃v w⦄, v < w → keep v → keep w)
    (hfit : D.Substochastic A) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (N B : ℕ) {floor : ℝ} (hfloor : 0 < floor)
    (hd : ∀ i < N, ∀ a, keep (D.level i a) → 2 ≤ dimension (D.level i a))
    (hdim : ∀ i < N, ∀ a, keep (D.level i a) → floor ≤ (dimension (D.level i a) : ℝ))
    (hwords : ∀ i < N, ∀ a, keep (D.level i a) → Fintype.card (D.Child i a) ≤ B)
    (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R) (u : D.Node N → Section T s)
    (physical : QG.Scalar.Microscopic.MixerTuple dimension → ℝ) {bias δ : ℝ} (hδ : bias < δ)
    (hphysical : ∀ z, |physical z - ∑ a ∈ Finset.univ.filter (fun a => keep (D.level N a)),
      conditionalScalar s R E (u a) * D.mass A ρ N a z| ≤ bias)
    (budget : ℝ≥0∞)
    (hbudget : ENNReal.ofReal ((N : ℝ) ^ 2 * (2 * B / floor)) ≤
      ENNReal.ofReal ((δ - bias) ^ 2) * budget) :
    QG.Scalar.Microscopic.mixerTupleHaar dimension {z | δ < |physical z -
      ∑ a ∈ Finset.univ.filter (fun a => keep (D.level N a)),
        conditionalScalar s R E (u a) * D.numerical A hfit N a|} ≤ budget := by
  refine strictPrefix_measure_bad_le D A ρ keep hkeep hfit hρ htrace N B hfloor hd hdim hwords
    _ (K := 1) hδ (fun z => ?_) budget (by simpa only [one_pow, one_mul] using hbudget)
  let p := ∑ a ∈ Finset.univ.filter (fun a => keep (D.level N a)),
    conditionalScalar s R E (u a) * D.mass A ρ N a z
  let q := ∑ a ∈ Finset.univ.filter (fun a => keep (D.level N a)),
    conditionalScalar s R E (u a) * D.numerical A hfit N a
  have hp : |p - q| ≤ D.discrepancy A ρ keep hfit N z := by
    dsimp [p, q]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact strictPrefix_nonterminal_test_le s D A ρ keep hfit N z R E hR u
  change |physical z - q| ≤ _
  rw [show physical z - q = (physical z - p) + (p - q) by ring, one_mul]
  exact (abs_add_le _ _).trans (add_le_add (hphysical z) hp)

/-- The numerical diagonal sum is zero for the physical test. This
requires the retained path readouts to be the actual canonical rows. -/
theorem diagonal_scalar_sum_zero {ι : Type*} (paths : Finset ι) (weights : ι → ℝ)
    (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (counts : SortedCountCoverage.CountFamily T) (hcap : entryPrice s T + entryPrice s T / 2 ≤ R ^ 5)
    (u : ι → Section T s) (hu : ∀ i ∈ paths, StationaryDiagonal s counts (u i)) :
    (∑ i ∈ paths, weights i * conditionalScalar s R E (u i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [conditionalScalar_diagonal s R E hR counts hcap (hu i hi), mul_zero]

/-- An installed scalar comparison at the selected mixer is transferred
back to the unnormalized physical section. The additional conditional
comparison identifies the selected scalar read with the reached section. -/
theorem nonterminalMean_le_of_selected {ι : Type*} (paths : Finset ι) (weights : ι → ℝ)
    (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (counts : SortedCountCoverage.CountFamily T) (hcap : entryPrice s T + entryPrice s T / 2 ≤ R ^ 5)
    (diag : ι → Section T s) (hdiag : ∀ i ∈ paths, StationaryDiagonal s counts (diag i))
    (u : Section T s) (selected reachedErr mixerErr : ℝ)
    (hreached : |conditionalScalar s R E u - selected| ≤ reachedErr)
    (hselected : |selected - ∑ i ∈ paths, weights i * conditionalScalar s R E (diag i)| ≤ mixerErr) :
    |nonterminalMean R s E u| ≤ (R ^ 5 * ‖u‖ ^ 2) * (reachedErr + mixerErr) := by
  rw [diagonal_scalar_sum_zero s paths weights R E hR counts hcap diag hdiag, sub_zero] at hselected
  have hm : 0 ≤ R ^ 5 * ‖u‖ ^ 2 := mul_nonneg (pow_nonneg hR 5) (sq_nonneg _)
  rw [nonterminalMean_eq_conditionalScalar s R E hR, abs_mul, abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [show conditionalScalar s R E u = (conditionalScalar s R E u - selected) + selected by ring]
  exact (abs_add_le _ _).trans (add_le_add hreached hselected)

/-- Specialization to the one fixed mixer tuple and the numerical
strict-path law. The selected physical law is supplied at this same tuple. -/
theorem nonterminalMean_le_of_fixed_mixer
    {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*}
    {start : Level} {dimension : Level → ℕ}
    (D : QG.Scalar.Microscopic.StrictHaarTree Level Edge start)
    (A : ∀ x y, Edge x y → Matrix (Fin (dimension y)) (Fin (dimension x)) ℂ)
    (hfit : D.Substochastic A) (N : ℕ) (keep : Level → Prop)
    (z : QG.Scalar.Microscopic.MixerTuple dimension) (physical : QG.Scalar.Microscopic.MixerTuple dimension → ℝ)
    (R : ℝ) (E : Exit (T.atKey s)) (hR : 0 ≤ R)
    (counts : SortedCountCoverage.CountFamily T) (hcap : entryPrice s T + entryPrice s T / 2 ≤ R ^ 5)
    (diag : D.Node N → Section T s)
    (hdiag : ∀ a, keep (D.level N a) → StationaryDiagonal s counts (diag a))
    (u : Section T s) (reachedErr mixerErr : ℝ)
    (hreached : |conditionalScalar s R E u - physical z| ≤ reachedErr)
    (hselected : |physical z - ∑ a ∈ Finset.univ.filter (fun a => keep (D.level N a)),
      D.numerical A hfit N a * conditionalScalar s R E (diag a)| ≤ mixerErr) :
    |nonterminalMean R s E u| ≤ (R ^ 5 * ‖u‖ ^ 2) * (reachedErr + mixerErr) :=
  nonterminalMean_le_of_selected s _ (D.numerical A hfit N) R E hR counts hcap diag
    (fun a ha => hdiag a (Finset.mem_filter.mp ha).2) u (physical z) reachedErr mixerErr hreached hselected

end History

section Reached

open SortedSectionClock (Section)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {T : Table B} {R : ℝ}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {D : Placement Y T} {C : Chart D} {N : Link D C}

/-- The nonterminal budget for the accepted ideal columns. The selected
physical law is an input at the one installed draw. The estimate retains
each setting's original conditional-to-physical weight and the full
reached-to-ideal error. -/
theorem ideal_nonterminal_budget_of_selected (Z : Sorted N A i h) (hR : 100 ≤ R)
    (v : Letters.E) (counts : SortedCountCoverage.CountFamily T)
    (E : ∀ s, Exit (T.atKey s)) (ideal : ∀ s, Section T s)
    {ι : Live B → Type*} (paths : ∀ s, Finset (ι s)) (weights : ∀ s, ι s → ℝ)
    (diag : ∀ s, ι s → Section T s)
    (hdiag : ∀ s ∈ Z.settings, ∀ a ∈ paths s, StationaryDiagonal s counts (diag s a))
    (selected reachedErr mixerErr : Live B → ℝ)
    (hreached : ∀ s ∈ Z.settings,
      |conditionalScalar s R (E s) (Z.view s (Z.state v)) - selected s| ≤ reachedErr s)
    (hselected : ∀ s ∈ Z.settings,
      |selected s - ∑ a ∈ paths s, weights s a * conditionalScalar s R (E s) (diag s a)| ≤ mixerErr s) :
    |∑ s ∈ Z.settings, nonterminalMean R s (E s) (ideal s)| ≤
      R ^ 5 * ∑ s ∈ Z.settings,
        ((‖ideal s‖ + ‖Z.view s (Z.state v)‖) * ‖ideal s - Z.view s (Z.state v)‖ +
          Z.weight s v * (reachedErr s + mixerErr s)) := by
  have hR₀ : 0 ≤ R := by linarith
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  let u := Z.view s (Z.state v)
  have hweight : Z.weight s v = ‖u‖ ^ 2 := by
    unfold Sorted.weight Sorted.branch u
    rw [Z.norm]
  have hm := nonterminalMean_le_of_selected s (paths s) (weights s) R (E s) hR₀ counts
    (count_half_price_le_cap_of_active Z hR hs) (diag s) (hdiag s hs) u
    (selected s) (reachedErr s) (mixerErr s) (hreached s hs) (hselected s hs)
  have ht := nonterminalMean_sub s R (E s) hR₀ (ideal s) u
  change |nonterminalMean R s (E s) (ideal s)| ≤ R ^ 5 *
    ((‖ideal s‖ + ‖u‖) * ‖ideal s - u‖ + Z.weight s v * (reachedErr s + mixerErr s))
  rw [show nonterminalMean R s (E s) (ideal s) =
    (nonterminalMean R s (E s) (ideal s) - nonterminalMean R s (E s) u) +
      nonterminalMean R s (E s) u by ring]
  exact (abs_add_le _ _).trans ((add_le_add ht hm).trans_eq (by rw [hweight]; ring))

end Reached

end QG.Scalar.Evaporation.SortedNonterminalMean
