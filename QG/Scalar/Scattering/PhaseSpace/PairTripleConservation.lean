import QG.Scalar.Scattering.PhaseSpace.ThreeBodySpectral
import QG.Scalar.Scattering.PhaseSpace.MeasureSymmetry
import QG.Scalar.Scattering.PhaseSpace.Delta
import QG.Scalar.Scattering.PhaseSpace.Spectator

/-! The marked pair-to-triple coarea branch in rest-fibre coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

local instance pairTripleConservationInstance0 : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance pairTripleConservationInstance1 : IsLocallyFiniteMeasure phaseTwo :=
  ⟨fun _ => ⟨univ, univ_mem, measure_lt_top phaseTwo univ⟩⟩

local instance pairTripleConservationInstance2 : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private abbrev MixedState := Shell 2 × Shell 3
private abbrev TripleFibre := Space3 × Angle
private abbrev TripleParameters := Four × TripleFibre
private abbrev PairParameters := Four × Angle
private abbrev MixedFibre := Angle × TripleFibre
private abbrev MixedTotals := Four × Four

/-- Append a separately observed third leg after the ordered hard pair. -/
def appendMarkedMomentum (p : Shell 2) (k : Space3) : Shell 3 :=
  Fin.append p (fun _ : Fin 1 => k)

private theorem appendMarkedMomentum_preserving :
    MeasurePreserving (fun z : Shell 2 × Space3 => appendMarkedMomentum z.1 z.2) volume volume := by
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  have he := (volume_preserving_funUnique (Fin 1) Space3).symm e
  exact (fin_append_volume_preserving (V := Space3) 2 1).comp
    ((MeasurePreserving.id (volume : Measure (Shell 2))).prod he)

private theorem onShell_appendMarkedMomentum (p : Shell 2) (k : Space3) :
    onShell (appendMarkedMomentum p k) = onShell p * legMeasure k := by
  simp only [onShell, Fin.prod_univ_three, Fin.prod_univ_two]
  rfl

private theorem total_appendMarkedMomentum (p : Shell 2) (k : Space3) :
    total (appendMarkedMomentum p k) = total p + nullVec k := by
  simp only [total, Fin.sum_univ_three, Fin.sum_univ_two]
  rfl

/-- The first two outgoing momenta form a future timelike pair. -/
def tripleHardTimelike : Set (Shell 3) := {q | (fun j : Fin 2 => q (j.castAdd 1)) ∈ pairTimelike}

private theorem continuous_total (n : ℕ) : Continuous (total (n := n)) := by
  unfold total nullVec
  fun_prop

private theorem isOpen_pairTimelike : IsOpen pairTimelike :=
  isOpen_lt (continuous_total 2).snd.norm (continuous_total 2).fst

theorem isOpen_tripleHardTimelike : IsOpen tripleHardTimelike := by
  have h : Continuous (fun q : Shell 3 => fun j : Fin 2 => q (j.castAdd 1)) :=
    continuous_pi fun j => continuous_apply (j.castAdd 1)
  exact isOpen_pairTimelike.preimage h

private theorem appendMarkedMomentum_mem_hardTimelike (p : Shell 2) (k : Space3) :
    appendMarkedMomentum p k ∈ tripleHardTimelike ↔ p ∈ pairTimelike := by
  simp [tripleHardTimelike, appendMarkedMomentum]

/-- The regular branch with a nonzero marked leg. -/
def pairTripleBranch : Set MixedState :=
  pairTimelike ×ˢ (tripleHardTimelike ∩ {q | q (2 : Fin 3) ≠ 0})

theorem isOpen_pairTripleBranch : IsOpen pairTripleBranch :=
  isOpen_pairTimelike.prod
    (isOpen_tripleHardTimelike.inter (isOpen_ne_fun (continuous_apply _) continuous_const))

private def triplePoint (z : TripleParameters) : Shell 3 :=
  appendMarkedMomentum (boostedRestPair (z.1 - nullVec z.2.1) z.2.2) z.2.1

private def tripleCut : Set TripleParameters := {z | z.2.1 ∈ threeBodySoftDomain z.1}

private theorem continuous_nullVec : Continuous nullVec := by unfold nullVec; fun_prop

private theorem isOpen_tripleCut : IsOpen tripleCut := by
  have hc : Continuous (fun z : TripleParameters => z.1 - nullVec z.2.1) :=
    continuous_fst.sub (continuous_nullVec.comp continuous_snd.fst)
  exact isOpen_futureCone.preimage hc

private theorem measurable_triplePoint : Measurable triplePoint := by
  have hr : Measurable (fun z : TripleParameters => (z.1 - nullVec z.2.1, z.2.2)) := by
    have hn : Measurable (fun z : TripleParameters => nullVec z.2.1) :=
      continuous_nullVec.measurable.comp measurable_snd.fst
    exact (measurable_fst.sub hn).prodMk measurable_snd.snd
  have hp := measurable_boostedRestPair.comp hr
  have h := appendMarkedMomentum_preserving.measurable.comp (hp.prodMk measurable_snd.fst)
  exact h

private theorem total_triplePoint {z : TripleParameters} (hz : z ∈ tripleCut) :
    total (triplePoint z) = z.1 := by
  rw [triplePoint, total_appendMarkedMomentum, total_boostedRestPair_add_nullVec z.1 z.2.1 hz]

private theorem triplePoint_mem_hardTimelike {z : TripleParameters} (hz : z ∈ tripleCut) :
    triplePoint z ∈ tripleHardTimelike := by
  rw [triplePoint, appendMarkedMomentum_mem_hardTimelike]
  change ‖(total _).2‖ < (total _).1
  rwa [total_boostedRestPair _ hz]

private def tripleFibreVolume : Measure TripleFibre :=
  (volume : Measure Space3).prod phaseTwo

local instance pairTripleConservationInstance3 : SFinite tripleFibreVolume := by unfold tripleFibreVolume; infer_instance

private def tripleSourceVolume : Measure TripleParameters :=
  ((volume : Measure Four).prod tripleFibreVolume).restrict tripleCut

private def markedWeight (k : Space3) : ℝ≥0∞ := ENNReal.ofReal (legMeasure k)

private theorem measurable_markedWeight : Measurable markedWeight := by
  unfold markedWeight legMeasure
  fun_prop

private def tripleSpectralSource : Measure TripleParameters :=
  tripleSourceVolume.withDensity (fun z => markedWeight z.2.1)

local instance pairTripleConservationInstance4 : SFinite tripleSourceVolume := by unfold tripleSourceVolume; infer_instance
local instance pairTripleConservationInstance5 : SFinite tripleSpectralSource := by unfold tripleSpectralSource; infer_instance

/-- The invariant three-body spectral measure on the hard-timelike chart. -/
def tripleHardSpectral : Measure (Shell 3) :=
  ((volume : Measure (Shell 3)).restrict tripleHardTimelike).withDensity
    (fun q => ENNReal.ofReal ((2 * Real.pi)^4 * onShell q))

private theorem measurable_spectralWeight (n : ℕ) :
    Measurable (fun q : Shell n => ENNReal.ofReal ((2 * Real.pi)^4 * onShell q)) := by
  unfold onShell legMeasure
  fun_prop

theorem tripleHardSpectral_eq_map :
    tripleHardSpectral = Measure.map triplePoint tripleSpectralSource := by
  apply Measure.ext_of_lintegral
  intro F hF
  let ψ := fun z : Shell 2 × Space3 => appendMarkedMomentum z.1 z.2
  have hψ : Measurable ψ := appendMarkedMomentum_preserving.measurable
  let G := fun q : Shell 3 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell q) * F q
  have hG : Measurable G := (measurable_spectralWeight 3).mul hF
  have hψCut : ψ ⁻¹' tripleHardTimelike = pairTimelike ×ˢ univ := by
    ext z
    simp [ψ, appendMarkedMomentum_mem_hardTimelike]
  have hWF : Measurable (fun z : TripleParameters => markedWeight z.2.1 * F (triplePoint z)) :=
    (measurable_markedWeight.comp measurable_snd.fst).mul (hF.comp measurable_triplePoint)
  have hGψ : Measurable (fun z : Shell 2 × Space3 => G (ψ z)) := hG.comp hψ
  have hweight : Measurable (fun z : TripleParameters => markedWeight z.2.1) :=
    measurable_markedWeight.comp measurable_snd.fst
  have hFP : Measurable (fun z : TripleParameters => F (triplePoint z)) :=
    hF.comp measurable_triplePoint
  calc
    _ = ∫⁻ q in tripleHardTimelike, G q := by
      rw [tripleHardSpectral, lintegral_withDensity_eq_lintegral_mul _ (measurable_spectralWeight 3) hF]
      rfl
    _ = ∫⁻ z in pairTimelike ×ˢ univ, G (ψ z) := by
      rw [← hψCut]
      exact (appendMarkedMomentum_preserving.setLIntegral_comp_preimage
        isOpen_tripleHardTimelike.measurableSet hG).symm
    _ = ∫⁻ k : Space3, ∫⁻ p in pairTimelike,
        ENNReal.ofReal ((2 * Real.pi)^4 * onShell p * legMeasure k) * F (appendMarkedMomentum p k) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod_symm' _ hGψ]
      simp only [G, ψ, onShell_appendMarkedMomentum, mul_assoc]
    _ = ∫⁻ P : Four, ∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
          markedWeight k * F (triplePoint (P, k, n)) ∂phaseTwo :=
      lintegral_threeBody_pairTimelike (hF.comp hψ)
    _ = ∫⁻ z : TripleParameters, markedWeight z.2.1 * F (triplePoint z) ∂tripleSourceVolume := by
      rw [tripleSourceVolume, ← lintegral_indicator isOpen_tripleCut.measurableSet,
        lintegral_prod _ (hWF.indicator isOpen_tripleCut.measurableSet).aemeasurable]
      refine lintegral_congr fun P => ?_
      have hslice : Measurable (fun z : TripleFibre =>
          tripleCut.indicator (fun z => markedWeight z.2.1 * F (triplePoint z)) (P, z)) :=
        (hWF.indicator isOpen_tripleCut.measurableSet).comp (measurable_const.prodMk measurable_id)
      rw [tripleFibreVolume, lintegral_prod _ hslice.aemeasurable,
        ← lintegral_indicator (measurableSet_threeBodySoftDomain P)]
      refine lintegral_congr fun k => ?_
      by_cases hk : k ∈ threeBodySoftDomain P
      · rw [indicator_of_mem hk]
        exact lintegral_congr fun n => (indicator_of_mem (show (P, k, n) ∈ tripleCut from hk)
          (fun z => markedWeight z.2.1 * F (triplePoint z))).symm
      · rw [indicator_of_notMem hk]
        symm
        exact (lintegral_congr fun n => indicator_of_notMem
          (show (P, k, n) ∉ tripleCut from hk) _).trans lintegral_zero
    _ = _ := by
      rw [lintegral_map hF measurable_triplePoint, tripleSpectralSource,
        lintegral_withDensity_eq_lintegral_mul _ hweight hFP]
      rfl

private abbrev MixedParameters := MixedTotals × MixedFibre
private abbrev fourVol : Measure Four := volume
private abbrev totalsVol : Measure MixedTotals := volume
private def mixedFibreVol : Measure MixedFibre := phaseTwo.prod tripleFibreVolume
local instance pairTripleConservationInstance6 : SFinite mixedFibreVol := by unfold mixedFibreVol; infer_instance

local instance pairTripleConservationInstance7 : fourVol.IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)

local instance pairTripleConservationInstance8 : IsLocallyFiniteMeasure tripleFibreVolume := by
  unfold tripleFibreVolume
  infer_instance

local instance pairTripleConservationInstance9 : IsLocallyFiniteMeasure mixedFibreVol := by
  unfold mixedFibreVol
  infer_instance

local instance pairTripleConservationInstance10 : IsFiniteMeasureOnCompacts totalsVol :=
  Measure.prod.instIsFiniteMeasureOnCompacts fourVol fourVol

local instance pairTripleConservationInstance11 : IsFiniteMeasureOnCompacts (totalsVol.prod mixedFibreVol) :=
  Measure.prod.instIsFiniteMeasureOnCompacts totalsVol mixedFibreVol

private def mixedUnshuffle : MixedParameters ≃ᵐ PairParameters × TripleParameters where
  toEquiv := Equiv.prodProdProdComm Four Four Angle TripleFibre
  measurable_toFun := by
    change Measurable (fun z : MixedParameters => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : PairParameters × TripleParameters =>
      ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    fun_prop

private theorem mixedUnshuffle_preserving :
    MeasurePreserving mixedUnshuffle (totalsVol.prod mixedFibreVol)
      ((fourVol.prod phaseTwo).prod (fourVol.prod tripleFibreVolume)) := by
  let μ := fourVol
  let ν := phaseTwo
  let τ := tripleFibreVolume
  have : SFinite μ := inferInstanceAs (SFinite fourVol)
  have : SFinite ν := inferInstanceAs (SFinite phaseTwo)
  have : SFinite τ := inferInstanceAs (SFinite tripleFibreVolume)
  have e₁ := measurePreserving_prodAssoc μ μ (ν.prod τ)
  have e₂ := (MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc μ ν τ).symm MeasurableEquiv.prodAssoc)
  have e₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id τ))
  have e₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν μ τ)
  have e₅ := (measurePreserving_prodAssoc μ ν (μ.prod τ)).symm MeasurableEquiv.prodAssoc
  exact e₅.comp (e₄.comp (e₃.comp (e₂.comp e₁)))

private def mixedPoint (z : MixedParameters) : MixedState :=
  (boostedRestPair z.1.1 z.2.1, triplePoint (z.1.2, z.2.2))

private def mixedCut : Set MixedParameters :=
  {z | z.1.1 ∈ futureCone ∧ (z.1.2, z.2.2) ∈ tripleCut ∧ z.2.2.1 ≠ 0}

private theorem isOpen_mixedCut : IsOpen mixedCut :=
  (isOpen_futureCone.preimage continuous_fst.fst).inter
    ((isOpen_tripleCut.preimage (continuous_fst.snd.prodMk continuous_snd.snd)).inter
      (isOpen_ne_fun continuous_snd.snd.fst continuous_const))

private def mixedCutTest (g : MixedState → ℝ) : MixedParameters → ℝ :=
  mixedCut.indicator (fun z => legMeasure z.2.2.1 * g (mixedPoint z))

private theorem legMeasure_nonneg (k : Space3) : 0 ≤ legMeasure k := by unfold legMeasure; positivity

private theorem legMeasure_zero : legMeasure 0 = 0 := by simp [legMeasure]

private theorem continuousAt_legMeasure {k : Space3} (hk : k ≠ 0) :
    ContinuousAt legMeasure k := by
  unfold legMeasure
  have h : 0 < ((2 * Real.pi)^3 * 2) := by positivity
  exact ((continuous_const.mul continuous_norm).continuousAt (x := k)).inv₀
    (mul_ne_zero h.ne' (norm_ne_zero_iff.mpr hk))

private theorem integral_mixedSpectral (g : MixedState → ℝ) (hg : Measurable g) :
    (∫ z, g z ∂pairSpectral.prod tripleHardSpectral) =
      ∫ z, mixedCutTest g z ∂totalsVol.prod mixedFibreVol := by
  let p := fun z : PairParameters => boostedRestPair z.1 z.2
  have hp : Measurable p := measurable_boostedRestPair
  let μ := (fourVol.restrict futureCone).prod phaseTwo
  let D := fun z : PairParameters × TripleParameters => g (Prod.map p triplePoint z)
  have hD : Measurable D := hg.comp (hp.prodMap measurable_triplePoint)
  let w := fun z : PairParameters × TripleParameters => markedWeight z.2.2.1
  have hw : Measurable w := measurable_markedWeight.comp measurable_snd.snd.fst
  let S := (futureCone ×ˢ (univ : Set Angle)) ×ˢ tripleCut
  have hS : MeasurableSet S :=
    (isOpen_futureCone.measurableSet.prod MeasurableSet.univ).prod isOpen_tripleCut.measurableSet
  let W := fun z : PairParameters × TripleParameters => legMeasure z.2.2.1 * D z
  have hsource : μ.prod tripleSourceVolume =
      ((fourVol.prod phaseTwo).prod (fourVol.prod tripleFibreVolume)).restrict S := by
    simp only [S, tripleSourceVolume, ← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  calc
    _ = ∫ z, D z ∂μ.prod tripleSpectralSource := by
      rw [pairSpectral_eq_map, tripleHardSpectral_eq_map, Measure.map_prod_map _ _ hp measurable_triplePoint,
        integral_map (hp.prodMap measurable_triplePoint).aemeasurable hg.aestronglyMeasurable]
    _ = ∫ z, W z ∂μ.prod tripleSourceVolume := by
      rw [tripleSpectralSource, prod_withDensity_right
        (show Measurable (fun y : TripleParameters => markedWeight y.2.1) from
          measurable_markedWeight.comp measurable_snd.fst),
        integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [W, w, markedWeight, ENNReal.toReal_ofReal (legMeasure_nonneg _), smul_eq_mul]
    _ = ∫ z, S.indicator W z ∂(fourVol.prod phaseTwo).prod (fourVol.prod tripleFibreVolume) := by
      rw [hsource, integral_indicator hS]
    _ = ∫ z, S.indicator W (mixedUnshuffle z) ∂totalsVol.prod mixedFibreVol :=
      (mixedUnshuffle_preserving.integral_comp' (S.indicator W)).symm
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : mixedUnshuffle z ∈ S
      · rw [indicator_of_mem hz]
        by_cases hk : z.2.2.1 = 0
        · have hc : z ∉ mixedCut := fun hc => hc.2.2 hk
          rw [mixedCutTest, indicator_of_notMem hc]
          change legMeasure z.2.2.1 * _ = 0
          rw [hk, legMeasure_zero, zero_mul]
        · have hc : z ∈ mixedCut := ⟨hz.1.1, hz.2, hk⟩
          rw [mixedCutTest, indicator_of_mem hc]
          rfl
      · have hc : z ∉ mixedCut := fun h => hz ⟨⟨h.1, mem_univ _⟩, h.2.1⟩
        rw [indicator_of_notMem hz, mixedCutTest, indicator_of_notMem hc]

private theorem tripleHardTimelike_total_sub (q : Shell 3) (hq : q ∈ tripleHardTimelike) :
    q 2 ∈ threeBodySoftDomain (total q) := by
  let p : Shell 2 := fun j => q (j.castAdd 1)
  have hq' : q = appendMarkedMomentum p (q 2) := by
    funext j
    fin_cases j <;> rfl
  have htotal : total q - nullVec (q 2) = total p := by
    conv_lhs => lhs; rw [hq']
    rw [total_appendMarkedMomentum, add_sub_cancel_right]
  change ‖(total q - nullVec (q 2)).2‖ < (total q - nullVec (q 2)).1
  rwa [htotal]

private theorem pairTimelike_massShell {p : Shell 2} (hp : p ∈ pairTimelike) : massShell p := by
  refine ⟨?_, invariantMass_pos_of_future (total p) hp⟩
  have ht : ‖p 0 + p 1‖ < ‖p 0‖ + ‖p 1‖ := by
    simpa only [pairTimelike, mem_ofPred_eq, total, Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, nullVec]
      using hp
  intro j
  fin_cases j
  · intro h
    have h₀ : p 0 = 0 := h
    simp [h₀] at ht
  · intro h
    have h₁ : p 1 = 0 := h
    simp [h₁] at ht

private theorem massShell_of_tripleBranch {q : Shell 3}
    (hq : q ∈ tripleHardTimelike) (hk : q (2 : Fin 3) ≠ 0) : massShell q := by
  let p : Shell 2 := fun j => q (j.castAdd 1)
  have h := pairTimelike_massShell (p := p) hq
  have hd := tripleHardTimelike_total_sub q hq
  have hP : ‖(total q).2‖ < (total q).1 := by
    let Q := total q - nullVec (q 2)
    have hQ : ‖Q.2‖ < Q.1 := hd
    have ht : total q = Q + nullVec (q 2) := (sub_add_cancel _ _).symm
    rw [ht]
    change ‖Q.2 + q 2‖ < Q.1 + ‖q 2‖
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hQ le_rfl)
  refine ⟨?_, invariantMass_pos_of_future (total q) hP⟩
  intro j
  fin_cases j
  · exact h.1 0
  · exact h.1 1
  · exact hk

private theorem pairTripleBranch_massShell {z : MixedState} (h : z ∈ pairTripleBranch) :
    massShell z.1 ∧ massShell z.2 :=
  ⟨pairTimelike_massShell h.1, massShell_of_tripleBranch h.2.1 h.2.2⟩

private theorem appendMarkedMomentum_continuous :
    Continuous (fun z : Shell 2 × Space3 => appendMarkedMomentum z.1 z.2) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact (continuous_apply (0 : Fin 2)).comp continuous_fst
  · exact (continuous_apply (1 : Fin 2)).comp continuous_fst
  · exact continuous_snd

private theorem continuousAt_pairPoint {z : PairParameters} (hz : z.1 ∈ futureCone) :
    ContinuousAt (fun y : PairParameters => boostedRestPair y.1 y.2) z := by
  have hm : 0 < invariantMass z.1 := invariantMass_pos_of_future z.1 hz
  have hE : 0 < z.1.1 := (norm_nonneg _).trans_lt hz
  have hcM : Continuous (fun y : PairParameters => invariantMass y.1) := by
    unfold invariantMass minkowski
    fun_prop
  rw [continuousAt_pi]
  intro i
  have hq : Continuous (fun y : PairParameters => nullVec (opposite (invariantMass y.1) y.2.val i)) := by
    fin_cases i <;> unfold nullVec opposite <;> fun_prop
  have hcoef : ContinuousAt (fun y : PairParameters =>
      ((nullVec (opposite (invariantMass y.1) y.2.val i)).1 +
        ⟪y.1.2, (nullVec (opposite (invariantMass y.1) y.2.val i)).2⟫_ℝ /
          (y.1.1 + invariantMass y.1)) / invariantMass y.1) z := by
    refine (hq.fst.continuousAt.add ?_).div hcM.continuousAt hm.ne'
    exact ((continuous_fst.snd.inner hq.snd).continuousAt.div
      (continuous_fst.fst.add hcM).continuousAt (add_pos hE hm).ne')
  exact hq.snd.continuousAt.add (hcoef.smul continuous_fst.snd.continuousAt)

private theorem continuousAt_triplePoint {z : TripleParameters} (hz : z ∈ tripleCut) :
    ContinuousAt triplePoint z := by
  have ha : Continuous (fun y : TripleParameters => (y.1 - nullVec y.2.1, y.2.2)) :=
    (continuous_fst.sub (continuous_nullVec.comp continuous_snd.fst)).prodMk continuous_snd.snd
  have hb := (continuousAt_pairPoint (z := (z.1 - nullVec z.2.1, z.2.2)) hz).comp_of_eq
    (ha.continuousAt (x := z)) rfl
  exact appendMarkedMomentum_continuous.continuousAt.comp
    (hb.prodMk continuous_snd.fst.continuousAt)

private theorem continuousAt_mixedPoint {z : MixedParameters} (hz : z ∈ mixedCut) :
    ContinuousAt mixedPoint z := by
  have h₁ : Continuous (fun z : MixedParameters => (z.1.1, z.2.1)) := by fun_prop
  have h₂ : Continuous (fun z : MixedParameters => (z.1.2, z.2.2)) := by fun_prop
  exact ((continuousAt_pairPoint (z := (z.1.1, z.2.1)) hz.1).comp_of_eq
    (h₁.continuousAt (x := z)) rfl).prodMk
      ((continuousAt_triplePoint (z := (z.1.2, z.2.2)) hz.2.1).comp_of_eq
        (h₂.continuousAt (x := z)) rfl)

private def testedCoordinates (z : MixedState) : MixedTotals × Space3 :=
  ((total z.1, total z.2), z.2 2)

private theorem continuous_testedCoordinates : Continuous testedCoordinates :=
  (((continuous_total 2).comp continuous_fst).prodMk ((continuous_total 3).comp continuous_snd)).prodMk
    ((continuous_apply (2 : Fin 3)).comp continuous_snd)

private def baseCoordinates (z : MixedParameters) : MixedTotals × Space3 := (z.1, z.2.2.1)

private theorem continuous_baseCoordinates : Continuous baseCoordinates := by
  unfold baseCoordinates
  fun_prop

private theorem testedCoordinates_mixedPoint {z : MixedParameters} (hz : z ∈ mixedCut) :
    testedCoordinates (mixedPoint z) = baseCoordinates z := by
  have hin := total_boostedRestPair z.1.1 hz.1 z.2.1
  have hout := total_triplePoint (z := (z.1.2, z.2.2)) hz.2.1
  exact Prod.ext (Prod.ext hin hout) rfl

private theorem mixedCut_of_testedCoordinates {x : MixedState} {z : MixedParameters}
    (hx : x ∈ pairTripleBranch) (he : testedCoordinates x = baseCoordinates z) :
    z ∈ mixedCut := by
  have hP := congrArg (fun y : MixedTotals × Space3 => y.1.1) he
  have hQ := congrArg (fun y : MixedTotals × Space3 => y.1.2) he
  have hk := congrArg Prod.snd he
  change total x.1 = z.1.1 at hP
  change total x.2 = z.1.2 at hQ
  change x.2 2 = z.2.2.1 at hk
  change z.1.1 ∈ futureCone ∧ z.2.2.1 ∈ threeBodySoftDomain z.1.2 ∧ z.2.2.1 ≠ 0
  rw [← hP, ← hQ, ← hk]
  exact ⟨hx.1, tripleHardTimelike_total_sub x.2 hx.2.1, hx.2.2⟩

private theorem mixedCutTest_eq_zero (g : MixedState → ℝ) {z : MixedParameters}
    (hz : baseCoordinates z ∉ testedCoordinates '' tsupport g) :
    mixedCutTest g z = 0 := by
  by_cases h : z ∈ mixedCut
  · rw [mixedCutTest, indicator_of_mem h]
    have hg : g (mixedPoint z) = 0 := by
      by_contra hg'
      exact hz ⟨mixedPoint z, subset_tsupport g hg', testedCoordinates_mixedPoint h⟩
    rw [hg, mul_zero]
  · exact indicator_of_notMem h _

private theorem mixedCutTest_regular (g : MixedState → ℝ) (hc : Continuous g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ pairTripleBranch) :
    Continuous (mixedCutTest g) ∧ HasCompactSupport (mixedCutTest g) := by
  let K := testedCoordinates '' tsupport g
  have hK : IsCompact K := hs.image continuous_testedCoordinates
  have hmem {z : MixedParameters} (hz : baseCoordinates z ∈ K) : z ∈ mixedCut := by
    obtain ⟨x, hx, he⟩ := hz
    exact mixedCut_of_testedCoordinates (ht hx) he
  constructor
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ mixedCut
    · have hleg := (continuousAt_legMeasure hz.2.2).comp_of_eq
        ((continuous_snd.snd.fst : Continuous (fun z : MixedParameters => z.2.2.1)).continuousAt
          (x := z)) rfl
      have hgc := hc.continuousAt.comp (continuousAt_mixedPoint hz)
      apply (hleg.mul hgc).congr
      filter_upwards [isOpen_mixedCut.mem_nhds hz] with y hy
      exact (indicator_of_mem hy (fun z => legMeasure z.2.2.1 * g (mixedPoint z))).symm
    · have h := (hK.isClosed.isOpen_compl.preimage continuous_baseCoordinates).mem_nhds
        (show z ∈ baseCoordinates ⁻¹' Kᶜ from fun hh => hz (hmem hh))
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [h] with y hy
      exact (mixedCutTest_eq_zero g hy).symm
  · have hk : IsCompact ((Prod.fst '' K) ×ˢ
        ((univ : Set Angle) ×ˢ ((Prod.snd '' K) ×ˢ (univ : Set Angle)))) :=
      (hK.image continuous_fst).prod (isCompact_univ.prod ((hK.image continuous_snd).prod isCompact_univ))
    apply hk.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hk.isClosed
    intro z hz
    have hm : baseCoordinates z ∈ K := by
      by_contra hn
      exact hz (mixedCutTest_eq_zero g hn)
    exact ⟨⟨baseCoordinates z, hm, rfl⟩,
      mem_univ _, ⟨baseCoordinates z, hm, rfl⟩, mem_univ _⟩

private def mixedAverage (g : MixedState → ℝ) (P : MixedTotals) : ℝ :=
  ∫ a, mixedCutTest g (P, a) ∂mixedFibreVol

private theorem mixedAverage_regular (g : MixedState → ℝ) (hc : Continuous g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ pairTripleBranch) :
    Continuous (mixedAverage g) ∧ HasCompactSupport (mixedAverage g) := by
  have h := mixedCutTest_regular g hc hs ht
  let T := Prod.snd '' tsupport (mixedCutTest g)
  let K := Prod.fst '' tsupport (mixedCutTest g)
  have hT : IsCompact T := h.2.image continuous_snd
  have hK : IsCompact K := h.2.image continuous_fst
  have hzero (P : MixedTotals) (a : MixedFibre) (ha : a ∉ T) : mixedCutTest g (P, a) = 0 := by
    by_contra hh
    exact ha ⟨(P, a), subset_tsupport _ hh, rfl⟩
  have hEq : mixedAverage g = fun P => ∫ a in T, mixedCutTest g (P, a) ∂mixedFibreVol := by
    funext P
    unfold mixedAverage
    rw [← integral_indicator hT.isClosed.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun a => by
      by_cases ha : a ∈ T
      · exact (indicator_of_mem ha (fun a => mixedCutTest g (P, a))).symm
      · exact (hzero P a ha).trans (indicator_of_notMem ha (fun a => mixedCutTest g (P, a))).symm)
  constructor
  · rw [hEq]
    exact continuous_parametric_integral_of_continuous
      (f := fun P a => mixedCutTest g (P, a)) h.1 hT
  · apply hK.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hK.isClosed
    intro P hP
    by_contra hn
    apply hP
    unfold mixedAverage
    have he : (fun a => mixedCutTest g (P, a)) = 0 := by
      funext a
      by_contra ha
      exact hn ⟨(P, a), subset_tsupport _ ha, rfl⟩
    simp [he]

private def mixedDeltaTest (g : MixedState → ℝ) (ε : ℝ) (z : MixedState) : ℝ :=
  g z * deltaApprox ε (total z.1 - total z.2)

private theorem measurable_mixedDeltaTest {g : MixedState → ℝ} (hg : Measurable g) (ε : ℝ) :
    Measurable (mixedDeltaTest g ε) := by
  have hm : Continuous (fun z : MixedState => total z.1 - total z.2) :=
    ((continuous_total 2).comp continuous_fst).sub ((continuous_total 3).comp continuous_snd)
  exact hg.mul ((measurable_deltaApprox ε).comp hm.measurable)

private theorem spectralWeight_nonneg {n : ℕ} (q : Shell n) :
    0 ≤ (2 * Real.pi)^4 * onShell q := by
  unfold onShell legMeasure
  positivity

private theorem coarea_mixed_weight_integral (g : MixedState → ℝ)
    (ht : tsupport g ⊆ pairTripleBranch) (ε : ℝ) :
    (∫ z, g z * (2 * Real.pi) ^ 4 * onShell z.1 * onShell z.2 *
      deltaApprox ε (total z.1 - total z.2) ∂(volume : Measure MixedState)) =
      ((2 * Real.pi)^4)⁻¹ * ∫ z, mixedDeltaTest g ε z ∂pairSpectral.prod tripleHardSpectral := by
  let w := fun z : MixedState =>
    ENNReal.ofReal ((2 * Real.pi)^4 * onShell z.1) * ENNReal.ofReal ((2 * Real.pi)^4 * onShell z.2)
  have hw : Measurable w := ((measurable_spectralWeight 2).comp measurable_fst).mul
    ((measurable_spectralWeight 3).comp measurable_snd)
  have hs := measurableSet_pairTimelike.prod isOpen_tripleHardTimelike.measurableSet
  rw [pairSpectral, tripleHardSpectral,
    prod_withDensity (measurable_spectralWeight 2) (measurable_spectralWeight 3),
    Measure.prod_restrict, integral_withDensity_eq_integral_toReal_smul hw
      (Eventually.of_forall fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
    ← integral_const_mul, ← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ pairTimelike ×ˢ tripleHardTimelike
  · rw [indicator_of_mem hz]
    simp only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (spectralWeight_nonneg _), smul_eq_mul,
      mixedDeltaTest]
    field_simp [Real.pi_ne_zero]
  · rw [indicator_of_notMem hz]
    have hg : g z = 0 := by
      by_contra hg
      have h := ht (subset_tsupport g hg)
      exact hz ⟨h.1, h.2.1⟩
    simp [hg]

private theorem mixedCutTest_delta_integrable (g : MixedState → ℝ) (hc : Continuous g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ pairTripleBranch) (ε : ℝ) :
    Integrable (fun z : MixedParameters =>
      mixedCutTest g z * deltaApprox ε (z.1.1 - z.1.2)) (totalsVol.prod mixedFibreVol) := by
  let B := {z : MixedParameters | ‖z.1.1 - z.1.2‖ < ε}
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have h := (mixedCutTest_regular g hc hs ht).1.integrable_of_hasCompactSupport
    (μ := totalsVol.prod mixedFibreVol) (mixedCutTest_regular g hc hs ht).2
  refine ((h.mul_const ((volume : Measure Four).real (Metric.ball 0 ε))⁻¹).indicator hB).congr
    (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ B
  · have hz' : ‖z.1.1 - z.1.2‖ < ε := hz
    simp only [indicator_of_mem hz, deltaApprox, ite_eq_left hz']
  · have hz' : ¬ ‖z.1.1 - z.1.2‖ < ε := hz
    simp only [indicator_of_notMem hz, deltaApprox, ite_eq_right hz', mul_zero]

private theorem integral_mixedSpectral_delta (g : MixedState → ℝ) (hc : Continuous g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ pairTripleBranch) (ε : ℝ) :
    (∫ z, mixedDeltaTest g ε z ∂pairSpectral.prod tripleHardSpectral) =
      ∫ P : MixedTotals, mixedAverage g P * deltaApprox ε (P.1 - P.2) ∂totalsVol := by
  rw [integral_mixedSpectral _ (measurable_mixedDeltaTest hc.measurable ε)]
  calc
    _ = ∫ z : MixedParameters,
        mixedCutTest g z * deltaApprox ε (z.1.1 - z.1.2) ∂totalsVol.prod mixedFibreVol := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ mixedCut
      · have hP : total (mixedPoint z).1 = z.1.1 := total_boostedRestPair _ hz.1 _
        have hQ : total (mixedPoint z).2 = z.1.2 := total_triplePoint (z := (z.1.2, z.2.2)) hz.2.1
        simp only [mixedCutTest, indicator_of_mem hz, mixedDeltaTest, hP, hQ, mul_assoc]
      · simp only [mixedCutTest, indicator_of_notMem hz, zero_mul]
    _ = _ := by
      rw [integral_prod _ (mixedCutTest_delta_integrable g hc hs ht ε)]
      simp only [mixedAverage, integral_mul_const]

private def mixedTotalsAdd : MixedTotals ≃ₜ MixedTotals where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv z := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem delta_diagonal_limit {H : MixedTotals → ℝ} (hc : Continuous H)
    (hs : HasCompactSupport H) :
    Tendsto (fun ε => ∫ P : MixedTotals, H P * deltaApprox ε (P.1 - P.2) ∂totalsVol)
      (𝓝[>] 0) (𝓝 (∫ P : Four, H (P, P) ∂fourVol)) := by
  let J := H ∘ mixedTotalsAdd
  have hJ : Continuous J := hc.comp mixedTotalsAdd.continuous
  have hJc : HasCompactSupport J := hs.comp_homeomorph mixedTotalsAdd
  have hP : MeasurePreserving mixedTotalsAdd.toMeasurableEquiv (fourVol.prod fourVol) totalsVol :=
    measurePreserving_add_prod fourVol fourVol
  have ha (z : MixedTotals) : mixedTotalsAdd.toMeasurableEquiv z = (z.1 + z.2, z.2) := rfl
  have ha' (z : MixedTotals) : mixedTotalsAdd z = (z.1 + z.2, z.2) := rfl
  have hchange (ε : ℝ) : (∫ z : MixedTotals, H z * deltaApprox ε (z.1 - z.2) ∂totalsVol) =
      ∫ z : MixedTotals, J z * deltaApprox ε z.1 ∂fourVol.prod fourVol := by
    have h := hP.integral_comp' (fun x => H x * deltaApprox ε (x.1 - x.2))
    simpa only [J, Function.comp_apply, ha, ha', add_sub_cancel_right] using h.symm
  simp_rw [hchange]
  have h := delta_product_limit fourVol J hJ hJc
  simpa only [J, Function.comp_apply, ha', zero_add] using h

private theorem conservingMeasure_pairTriple_test (g : MixedState → ℝ) (hc : Continuous g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ pairTripleBranch) :
    Integrable g (conservingMeasure 2 3) ∧
      (∫ z, g z ∂conservingMeasure 2 3) =
        ((2 * Real.pi)^4)⁻¹ * ∫ P : Four, mixedAverage g (P, P) ∂fourVol := by
  obtain ⟨hI, hlim⟩ := (conservingMeasure_spec 2 3).2 g hc hs
    (fun _ hz => pairTripleBranch_massShell (ht hz))
  refine ⟨hI, tendsto_nhds_unique hlim ?_⟩
  simp_rw [coarea_mixed_weight_integral g ht, integral_mixedSpectral_delta g hc hs ht]
  have hreg := mixedAverage_regular g hc hs ht
  exact (delta_diagonal_limit hreg.1 hreg.2).const_mul _

private abbrev MixedDiagonal := Four × MixedFibre

private def diagonalParameters (x : MixedDiagonal) : MixedParameters := ((x.1, x.1), x.2)

private theorem continuous_diagonalParameters : Continuous diagonalParameters := by
  unfold diagonalParameters
  fun_prop

/-- Shared total, incoming angle, marked momentum, and outgoing hard-pair angle. -/
def pairTripleFibreMap (x : MixedDiagonal) : MixedState :=
  (boostedRestPair x.1 x.2.1, triplePoint (x.1, x.2.2))

theorem measurable_pairTripleFibreMap : Measurable pairTripleFibreMap := by
  have hargs : Measurable (fun x : MixedDiagonal => (x.1, x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hargs' : Measurable (fun x : MixedDiagonal => (x.1, x.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hp := measurable_boostedRestPair.comp hargs
  have hq := measurable_triplePoint.comp hargs'
  exact hp.prodMk hq

/-- The common total is timelike and the nonzero marked leg leaves a timelike
outgoing hard-pair total. -/
def pairTripleFibreDomain : Set MixedDiagonal := diagonalParameters ⁻¹' mixedCut

theorem isOpen_pairTripleFibreDomain : IsOpen pairTripleFibreDomain :=
  isOpen_mixedCut.preimage continuous_diagonalParameters

private def diagonalVolume : Measure MixedDiagonal := fourVol.prod mixedFibreVol
private def diagonalSource : Measure MixedDiagonal := diagonalVolume.restrict pairTripleFibreDomain
private def diagonalWeight (z : MixedDiagonal) : ℝ≥0∞ := markedWeight z.2.2.1

private theorem measurable_diagonalWeight : Measurable diagonalWeight :=
  measurable_markedWeight.comp measurable_snd.snd.fst

local instance pairTripleConservationInstance12 : IsFiniteMeasureOnCompacts diagonalVolume := by
  unfold diagonalVolume
  exact Measure.prod.instIsFiniteMeasureOnCompacts fourVol mixedFibreVol

/-- Rest-fibre measure with the canonical `(2π)^(-4)` coarea normalization. -/
def pairTripleBranchMeasure : Measure MixedState :=
  ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) •
    Measure.map pairTripleFibreMap (diagonalSource.withDensity diagonalWeight)

private theorem pairTripleFibreMap_mem_branch {x : MixedDiagonal} (hx : x ∈ pairTripleFibreDomain) :
    pairTripleFibreMap x ∈ pairTripleBranch := by
  have h : diagonalParameters x ∈ mixedCut := hx
  have hP : x.1 ∈ futureCone := h.1
  refine ⟨?_, triplePoint_mem_hardTimelike (z := (x.1, x.2.2)) h.2.1, h.2.2⟩
  change ‖(total (boostedRestPair x.1 x.2.1)).2‖ < (total (boostedRestPair x.1 x.2.1)).1
  rw [total_boostedRestPair _ hP]
  exact hP

private theorem ae_pairTripleBranchMeasure : ∀ᵐ z ∂pairTripleBranchMeasure, z ∈ pairTripleBranch := by
  have hs : ∀ᵐ x ∂diagonalSource.withDensity diagonalWeight, x ∈ pairTripleFibreDomain :=
    (withDensity_absolutelyContinuous diagonalSource diagonalWeight).ae_le
      (ae_restrict_mem isOpen_pairTripleFibreDomain.measurableSet)
  exact Measure.ae_smul_measure
    ((ae_map_iff measurable_pairTripleFibreMap.aemeasurable isOpen_pairTripleBranch.measurableSet).mpr
      (hs.mono fun _ hx => pairTripleFibreMap_mem_branch hx)) _

private def diagonalMixedTest (g : MixedState → ℝ) (x : MixedDiagonal) : ℝ :=
  mixedCutTest g (diagonalParameters x)

private theorem diagonalMixedTest_integrable (g : MixedState → ℝ) (hc : Continuous g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ pairTripleBranch) :
    Integrable (diagonalMixedTest g) diagonalVolume := by
  have h := mixedCutTest_regular g hc hs ht
  let K := Prod.fst '' (Prod.fst '' tsupport (mixedCutTest g))
  let T := Prod.snd '' tsupport (mixedCutTest g)
  have hK : IsCompact K := (h.2.image continuous_fst).image continuous_fst
  have hT : IsCompact T := h.2.image continuous_snd
  have hcont : Continuous (diagonalMixedTest g) := h.1.comp continuous_diagonalParameters
  apply hcont.integrable_of_hasCompactSupport
  have hk := hK.prod hT
  apply hk.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ hk.isClosed
  intro x hx
  have hx' : diagonalParameters x ∈ tsupport (mixedCutTest g) := subset_tsupport _ hx
  exact ⟨⟨(x.1, x.1), ⟨diagonalParameters x, hx', rfl⟩, rfl⟩,
    ⟨diagonalParameters x, hx', rfl⟩⟩

private theorem pairTripleBranchMeasure_test (g : MixedState → ℝ) (hc : Continuous g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ pairTripleBranch) :
    Integrable g pairTripleBranchMeasure ∧
      (∫ z, g z ∂pairTripleBranchMeasure) =
        ((2 * Real.pi)^4)⁻¹ * ∫ P : Four, mixedAverage g (P, P) ∂fourVol := by
  have hd := diagonalMixedTest_integrable g hc hs ht
  let f := fun x : MixedDiagonal => g (pairTripleFibreMap x)
  let w := fun x : MixedDiagonal => legMeasure x.2.2.1 * f x
  have hTest : diagonalMixedTest g = pairTripleFibreDomain.indicator w := by
    funext x
    rfl
  have hfinite : ∀ᵐ x ∂diagonalSource, diagonalWeight x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hR : Integrable w diagonalSource := by
    rw [hTest, integrable_indicator_iff isOpen_pairTripleFibreDomain.measurableSet] at hd
    exact hd
  constructor
  · have hf : Integrable f (diagonalSource.withDensity diagonalWeight) := by
      apply (integrable_withDensity_iff_integrable_smul' measurable_diagonalWeight hfinite).mpr
      simpa only [diagonalWeight, markedWeight, ENNReal.toReal_ofReal (legMeasure_nonneg _),
        smul_eq_mul] using hR
    exact ((integrable_map_measure hc.aestronglyMeasurable
      measurable_pairTripleFibreMap.aemeasurable).mpr hf).smul_measure ENNReal.ofReal_ne_top
  · rw [pairTripleBranchMeasure, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (((2 * Real.pi)^4)⁻¹ : ℝ)),
      integral_map measurable_pairTripleFibreMap.aemeasurable hc.aestronglyMeasurable]
    congr 1
    calc
      _ = ∫ x, w x ∂diagonalSource := by
        rw [integral_withDensity_eq_integral_toReal_smul measurable_diagonalWeight hfinite]
        simp only [diagonalWeight, markedWeight, ENNReal.toReal_ofReal (legMeasure_nonneg _),
          smul_eq_mul, w, f]
      _ = ∫ x, diagonalMixedTest g x ∂diagonalVolume := by
        rw [hTest, integral_indicator isOpen_pairTripleFibreDomain.measurableSet]
        rfl
      _ = _ := by
        rw [diagonalVolume, integral_prod _ hd]
        rfl

/-- Compact regular coarea tests on the marked branch are exactly the
common-total rest-fibre integral with the physical normalization. -/
theorem integral_conservingMeasure_pairTriple_branch (g : MixedState → ℝ) (hc : Continuous g)
    (hs : HasCompactSupport g) (ht : tsupport g ⊆ pairTripleBranch) :
    Integrable g (conservingMeasure 2 3) ∧ Integrable g pairTripleBranchMeasure ∧
      (∫ z, g z ∂conservingMeasure 2 3) = ∫ z, g z ∂pairTripleBranchMeasure := by
  have ha := conservingMeasure_pairTriple_test g hc hs ht
  have hb := pairTripleBranchMeasure_test g hc hs ht
  exact ⟨ha.1, hb.1, ha.2.trans hb.2.symm⟩

/-- The pair-to-three conserving measure restricted to the open marked branch
is the normalized, common-total pushforward of its rest fibres. -/
theorem conservingMeasure_pairTriple_restrict_eq :
    (conservingMeasure 2 3).restrict pairTripleBranch = pairTripleBranchMeasure := by
  refine measure_ext_open isOpen_pairTripleBranch
    (ae_restrict_mem isOpen_pairTripleBranch.measurableSet) ae_pairTripleBranchMeasure ?_
  intro g hc hs ht
  obtain ⟨ha, hb, he⟩ := integral_conservingMeasure_pairTriple_branch g hc hs ht
  refine ⟨ha.integrableOn, hb, ?_⟩
  rw [← integral_indicator isOpen_pairTripleBranch.measurableSet,
    indicator_eq_self.mpr ((subset_tsupport g).trans ht)]
  exact he

/-- The incoming timelike condition holds almost everywhere under the
conserving measure, so the restriction can be stated using only outgoing legs. -/
theorem conservingMeasure_pairTriple_restrict_outgoing_eq :
    (conservingMeasure 2 3).restrict
      (univ ×ˢ (tripleHardTimelike ∩ {q | q (2 : Fin 3) ≠ 0})) =
        pairTripleBranchMeasure := by
  rw [← conservingMeasure_pairTriple_restrict_eq]
  apply Measure.restrict_congr_set
  filter_upwards [(conservingMeasure_spec 2 3).1] with z hz
  have hm := hz.1.2
  unfold invariantMass at hm
  have hh := Real.sqrt_pos.mp hm
  rw [minkowski, real_inner_self_eq_norm_sq] at hh
  have hE : 0 ≤ (total z.1).1 := by
    simp only [total, Prod.fst_sum, nullVec]
    positivity
  have hP : z.1 ∈ pairTimelike := by
    change ‖(total z.1).2‖ < (total z.1).1
    nlinarith [norm_nonneg (total z.1).2]
  exact propext ⟨fun h => ⟨hP, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩

/-- The diagonal coarea identity for arbitrary nonnegative measurable tests,
with the separate marked leg integrated inside the common-total fibre. -/
theorem lintegral_conservingMeasure_pairTriple_branch {g : Shell 2 × Shell 3 → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ z in pairTripleBranch, g z ∂conservingMeasure 2 3) =
      ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
        ∫⁻ P in futureCone, ∫⁻ u : Angle, ∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
          ENNReal.ofReal (legMeasure k) * g (pairTripleFibreMap (P, u, k, n)) ∂phaseTwo
          ∂volume ∂phaseTwo ∂volume := by
  have hmap : Measurable (fun z : MixedDiagonal => g (pairTripleFibreMap z)) :=
    hg.comp measurable_pairTripleFibreMap
  let F (z : MixedDiagonal) := diagonalWeight z * g (pairTripleFibreMap z)
  let G := pairTripleFibreDomain.indicator F
  have hG : Measurable G :=
    (measurable_diagonalWeight.mul hmap).indicator isOpen_pairTripleFibreDomain.measurableSet
  rw [conservingMeasure_pairTriple_restrict_eq, pairTripleBranchMeasure, lintegral_smul_measure,
    lintegral_map hg measurable_pairTripleFibreMap,
    lintegral_withDensity_eq_lintegral_mul _ measurable_diagonalWeight hmap]
  change ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * ∫⁻ z, F z ∂diagonalSource = _
  congr 1
  rw [diagonalSource, ← lintegral_indicator isOpen_pairTripleFibreDomain.measurableSet]
  change ∫⁻ z, G z ∂fourVol.prod mixedFibreVol = _
  rw [lintegral_prod _ hG.aemeasurable, ← lintegral_indicator isOpen_futureCone.measurableSet]
  refine lintegral_congr (μ := fourVol) fun P => ?_
  by_cases hP : P ∈ futureCone
  · rw [indicator_of_mem hP]
    have hGP : Measurable (fun z : MixedFibre => G (P, z)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    unfold mixedFibreVol at *
    rw [lintegral_prod _ hGP.aemeasurable]
    refine lintegral_congr (μ := phaseTwo) fun u => ?_
    have hGPU : Measurable (fun z : TripleFibre => G (P, u, z)) :=
      hGP.comp (measurable_const.prodMk measurable_id)
    rw [tripleFibreVolume, lintegral_prod _ hGPU.aemeasurable,
      ← lintegral_indicator (measurableSet_threeBodySoftDomain P)]
    refine lintegral_congr (μ := (volume : Measure Space3)) fun k => ?_
    by_cases hk : k ∈ threeBodySoftDomain P
    · rw [indicator_of_mem hk]
      refine lintegral_congr (μ := phaseTwo) fun n => ?_
      by_cases hk₀ : k = 0
      · subst k
        simp [G, pairTripleFibreDomain, diagonalParameters, mixedCut, F,
          diagonalWeight, markedWeight, legMeasure_zero]
      · have hz : (P, u, k, n) ∈ pairTripleFibreDomain := ⟨hP, hk, hk₀⟩
        exact indicator_of_mem hz F
    · rw [indicator_of_notMem hk]
      have hg₀ (n : Angle) : G (P, u, k, n) = 0 :=
        indicator_of_notMem (fun hz => hk hz.2.1) F
      simp only [hg₀, lintegral_zero]
  · rw [indicator_of_notMem hP]
    have hg₀ (z : MixedFibre) : G (P, z) = 0 :=
      indicator_of_notMem (fun hz => hP hz.1) F
    simp only [hg₀, lintegral_zero]

/-- The marked parametrization is the explicit vector with hard pair first. -/
theorem pairTripleFibreMap_apply (P : Four) (u : Angle) (k : Space3) (n : Angle) :
    pairTripleFibreMap (P, u, k, n) =
      (boostedRestPair P u, ![boostedRestPair (P - nullVec k) n 0,
        boostedRestPair (P - nullVec k) n 1, k]) := by
  unfold pairTripleFibreMap triplePoint appendMarkedMomentum
  congr 1
  funext j
  fin_cases j <;> rfl

end QG.Scalar.Scattering
