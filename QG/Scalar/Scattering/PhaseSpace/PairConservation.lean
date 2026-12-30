import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure
import QG.Scalar.Scattering.PhaseSpace.MeasureSymmetry
import QG.Scalar.Scattering.PhaseSpace.Delta

/-! Two-body coarea conservation in coordinates given by the common total
and the independent angles of the two rest-frame pairs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private abbrev PairState := Shell 2 × Shell 2
private abbrev PairTotals := Four × Four
private abbrev PairAngles := Angle × Angle

local instance pairConservationInstance0 : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance pairConservationInstance1 : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-- The two ordered momentum pairs at a common total and independent rest angles. -/
def pairConservationMap (z : Four × PairAngles) : PairState :=
  (boostedRestPair z.1 z.2.1, boostedRestPair z.1 z.2.2)

theorem measurable_pairConservationMap : Measurable pairConservationMap := by
  have h₁ : Measurable (fun z : Four × PairAngles => (z.1, z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have h₂ : Measurable (fun z : Four × PairAngles => (z.1, z.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have h₁' := measurable_boostedRestPair.comp h₁
  have h₂' := measurable_boostedRestPair.comp h₂
  unfold pairConservationMap
  exact h₁'.prodMk h₂'

private abbrev angularProduct : Measure PairAngles := phaseTwo.prod phaseTwo
private abbrev restDiagonalSource : Measure (Four × PairAngles) :=
  (volume.restrict futureCone).prod angularProduct

/-- The common-total rest-pair candidate with the canonical conserving normalization. -/
def pairRestConservingMeasure : Measure PairState :=
  ENNReal.ofReal (((2 * Real.pi) ^ 4)⁻¹) •
    Measure.map pairConservationMap restDiagonalSource

theorem ae_pairRestConservingMeasure :
    ∀ᵐ z ∂pairRestConservingMeasure,
      massShell z.1 ∧ massShell z.2 ∧ total z.1 = total z.2 := by
  have hP : ∀ᵐ z : Four × PairAngles ∂restDiagonalSource, z.1 ∈ futureCone :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem isOpen_futureCone.measurableSet)
  have h : ∀ᵐ z : Four × PairAngles ∂restDiagonalSource,
      massShell (pairConservationMap z).1 ∧ massShell (pairConservationMap z).2 ∧
        total (pairConservationMap z).1 = total (pairConservationMap z).2 := by
    filter_upwards [hP] with z hz
    exact ⟨massShell_boostedRestPair z.1 hz z.2.1, massShell_boostedRestPair z.1 hz z.2.2,
      (total_boostedRestPair z.1 hz z.2.1).trans (total_boostedRestPair z.1 hz z.2.2).symm⟩
  have htot : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  have hs : MeasurableSet {z : PairState | massShell z.1 ∧ massShell z.2 ∧ total z.1 = total z.2} :=
    (isOpen_massShell.measurableSet.preimage measurable_fst).inter
      ((isOpen_massShell.measurableSet.preimage measurable_snd).inter
        (isClosed_eq (htot.comp continuous_fst) (htot.comp continuous_snd)).measurableSet)
  have hm := (ae_map_iff measurable_pairConservationMap.aemeasurable hs).mpr h
  change ∀ᵐ z ∂ENNReal.ofReal (((2 * Real.pi) ^ 4)⁻¹) •
      Measure.map pairConservationMap restDiagonalSource, _
  exact Measure.ae_smul_measure hm _

private def pairTotals (z : PairState) : PairTotals := (total z.1, total z.2)

private theorem continuous_pairTotals : Continuous pairTotals := by
  unfold pairTotals total nullVec
  fun_prop

private theorem massShell_pairTimelike {p : Shell 2} (hp : massShell p) : p ∈ pairTimelike := by
  have hm := hp.2
  unfold invariantMass at hm
  have h := Real.sqrt_pos.mp hm
  rw [minkowski, real_inner_self_eq_norm_sq] at h
  have hE : 0 ≤ (total p).1 := by
    simp only [total, Prod.fst_sum, nullVec]
    positivity
  change ‖(total p).2‖ < (total p).1
  nlinarith [norm_nonneg (total p).2]

theorem continuousAt_boostedRestPair {z : Four × Angle} (hz : z.1 ∈ futureCone) :
    ContinuousAt (fun y : Four × Angle => boostedRestPair y.1 y.2) z := by
  have hm : 0 < invariantMass z.1 := invariantMass_pos_of_future z.1 hz
  have hE : 0 < z.1.1 := (norm_nonneg _).trans_lt hz
  have hcM : Continuous (fun y : Four × Angle => invariantMass y.1) := by
    unfold invariantMass minkowski
    fun_prop
  rw [continuousAt_pi]
  intro i
  have hq : Continuous (fun y : Four × Angle => nullVec (opposite (invariantMass y.1) y.2.val i)) := by
    fin_cases i <;> unfold nullVec opposite <;> fun_prop
  have hcoef : ContinuousAt (fun y : Four × Angle =>
      ((nullVec (opposite (invariantMass y.1) y.2.val i)).1 +
        ⟪y.1.2, (nullVec (opposite (invariantMass y.1) y.2.val i)).2⟫_ℝ /
          (y.1.1 + invariantMass y.1)) / invariantMass y.1) z := by
    refine (hq.fst.continuousAt.add ?_).div hcM.continuousAt hm.ne'
    exact ((continuous_fst.snd.inner hq.snd).continuousAt.div
      (continuous_fst.fst.add hcM).continuousAt (add_pos hE hm).ne')
  exact hq.snd.continuousAt.add (hcoef.smul continuous_fst.snd.continuousAt)

private def independentPairs (z : PairTotals × PairAngles) : PairState :=
  (boostedRestPair z.1.1 z.2.1, boostedRestPair z.1.2 z.2.2)

private def angularCut (f : PairState → ℝ) (z : PairTotals × PairAngles) : ℝ :=
  (futureCone ×ˢ futureCone).indicator (fun _ => f (independentPairs z)) z.1

private theorem angularCut_eq_zero (f : PairState → ℝ)
    {z : PairTotals × PairAngles} (hz : z.1 ∉ pairTotals '' tsupport f) :
    angularCut f z = 0 := by
  by_cases h : z.1 ∈ futureCone ×ˢ futureCone
  · rw [angularCut, indicator_of_mem h]
    by_contra hn
    apply hz
    refine ⟨independentPairs z, subset_tsupport f hn, ?_⟩
    exact Prod.ext (total_boostedRestPair z.1.1 h.1 z.2.1)
      (total_boostedRestPair z.1.2 h.2 z.2.2)
  · exact indicator_of_notMem h _

set_option maxHeartbeats 600000 in
private theorem angularCut_regular (f : PairState → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Continuous (angularCut f) ∧ HasCompactSupport (angularCut f) := by
  let K := pairTotals '' tsupport f
  have hK : IsCompact K := hs.image continuous_pairTotals
  have hKC : K ⊆ futureCone ×ˢ futureCone := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨massShell_pairTimelike (ht z hz).1, massShell_pairTimelike (ht z hz).2⟩
  have hC : IsOpen (futureCone ×ˢ futureCone) := isOpen_futureCone.prod isOpen_futureCone
  constructor
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.1 ∈ futureCone ×ˢ futureCone
    · have ha₁ : Continuous (fun y : PairTotals × PairAngles => (y.1.1, y.2.1)) := by fun_prop
      have ha₂ : Continuous (fun y : PairTotals × PairAngles => (y.1.2, y.2.2)) := by fun_prop
      have hB₁ := continuousAt_boostedRestPair (z := (z.1.1, z.2.1)) hz.1
      have hB₂ := continuousAt_boostedRestPair (z := (z.1.2, z.2.2)) hz.2
      have h₁ := hB₁.comp_of_eq (ha₁.continuousAt (x := z)) rfl
      have h₂ := hB₂.comp_of_eq (ha₂.continuousAt (x := z)) rfl
      have hc' : ContinuousAt (fun y => f (independentPairs y)) z :=
        hc.continuousAt.comp (h₁.prodMk h₂)
      apply hc'.congr
      filter_upwards [(hC.preimage continuous_fst).mem_nhds hz] with y hy
      exact (indicator_of_mem hy (fun _ => f (independentPairs y))).symm
    · have hh : z ∈ Prod.fst ⁻¹' Kᶜ := fun h => hz (hKC h)
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hh] with y hy
      exact (angularCut_eq_zero f hy).symm
  · have hcompact : IsCompact (K ×ˢ (univ : Set PairAngles)) := hK.prod isCompact_univ
    apply hcompact.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hcompact.isClosed
    intro z hz
    exact ⟨by_contra fun hz' => hz (angularCut_eq_zero f hz'), mem_univ _⟩

private def angularAverage (f : PairState → ℝ) (z : PairTotals) : ℝ :=
  ∫ n, angularCut f (z, n) ∂angularProduct

private theorem angularAverage_regular (f : PairState → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Continuous (angularAverage f) ∧ HasCompactSupport (angularAverage f) := by
  have hK := hs.image continuous_pairTotals
  constructor
  · change Continuous (fun z : PairTotals => ∫ n, angularCut f (z, n) ∂angularProduct)
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := angularProduct)
        (f := fun z n => angularCut f (z, n)) (angularCut_regular f hc hs ht).1 isCompact_univ)
  · apply hK.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hK.isClosed
    intro z hz
    by_contra hz'
    apply hz
    unfold angularAverage
    simp only [angularCut_eq_zero f (z := (z, _)) hz', integral_zero]

private def angularUnshuffle : (PairTotals × PairAngles) ≃ᵐ (Four × Angle) × (Four × Angle) where
  toEquiv := Equiv.prodProdProdComm Four Four Angle Angle
  measurable_toFun := by
    change Measurable (fun z : PairTotals × PairAngles => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : (Four × Angle) × (Four × Angle) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    fun_prop

private theorem measurePreserving_angularUnshuffle (μ : Measure Four) [SFinite μ] :
    MeasurePreserving angularUnshuffle ((μ.prod μ).prod angularProduct)
      ((μ.prod phaseTwo).prod (μ.prod phaseTwo)) := by
  let ν : Measure Angle := phaseTwo
  have : SFinite ν := inferInstanceAs (SFinite phaseTwo)
  have e₁ := measurePreserving_prodAssoc μ μ (ν.prod ν)
  have e₂ := (MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc μ ν ν).symm MeasurableEquiv.prodAssoc)
  have e₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ν))
  have e₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν μ ν)
  have e₅ := (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm MeasurableEquiv.prodAssoc
  exact e₅.comp (e₄.comp (e₃.comp (e₂.comp e₁)))

private abbrev shellVolume : Measure PairState := volume
private abbrev totalVolume : Measure PairTotals := volume
private abbrev fourVolume : Measure Four := volume

local instance pairConservationInstance2 : fourVolume.IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)

local instance pairConservationInstance3 : IsFiniteMeasureOnCompacts totalVolume :=
  Measure.prod.instIsFiniteMeasureOnCompacts fourVolume fourVolume

local instance pairConservationInstance4 : IsFiniteMeasureOnCompacts (totalVolume.prod angularProduct) :=
  Measure.prod.instIsFiniteMeasureOnCompacts totalVolume angularProduct

local instance pairConservationInstance5 : IsFiniteMeasureOnCompacts (fourVolume.prod angularProduct) :=
  Measure.prod.instIsFiniteMeasureOnCompacts fourVolume angularProduct

private theorem pairWeight_pos (p : Shell 2) :
    0 ≤ (2 * Real.pi) ^ 4 * onShell p := by
  unfold onShell legMeasure
  positivity

private theorem measurable_pairWeight :
    Measurable (fun p : Shell 2 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)) := by
  unfold onShell legMeasure
  fun_prop

private theorem continuous_pairMismatch : Continuous (fun z : PairState => total z.1 - total z.2) :=
  continuous_pairTotals.fst.sub continuous_pairTotals.snd

private def deltaTest (f : PairState → ℝ) (ε : ℝ) (z : PairState) : ℝ :=
  f z * deltaApprox ε (total z.1 - total z.2)

private theorem measurable_deltaTest (f : PairState → ℝ) (hc : Measurable f) (ε : ℝ) :
    Measurable (deltaTest f ε) :=
  hc.mul ((measurable_deltaApprox ε).comp continuous_pairMismatch.measurable)

private theorem coarea_weight_integral (f : PairState → ℝ)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) (ε : ℝ) :
    (∫ z, f z * (2 * Real.pi) ^ 4 * onShell z.1 * onShell z.2 *
      deltaApprox ε (total z.1 - total z.2) ∂shellVolume) =
      ((2 * Real.pi)^4)⁻¹ * ∫ z, deltaTest f ε z ∂pairSpectral.prod pairSpectral := by
  let w := fun p : Shell 2 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)
  have hw : Measurable w := measurable_pairWeight
  have hww : Measurable (fun z : PairState => w z.1 * w z.2) :=
    (hw.comp measurable_fst).mul (hw.comp measurable_snd)
  have hs := measurableSet_pairTimelike.prod measurableSet_pairTimelike
  rw [pairSpectral, prod_withDensity hw hw, Measure.prod_restrict,
    integral_withDensity_eq_integral_toReal_smul hww
      (Eventually.of_forall fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
    ← integral_const_mul, ← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ pairTimelike ×ˢ pairTimelike
  · rw [indicator_of_mem hz]
    simp only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pairWeight_pos _), smul_eq_mul,
      deltaTest]
    field_simp [Real.pi_ne_zero]
  · rw [indicator_of_notMem hz]
    have hf : f z = 0 := by
      by_contra hf
      have h := ht z (subset_tsupport f hf)
      exact hz ⟨massShell_pairTimelike h.1, massShell_pairTimelike h.2⟩
    simp [hf]

private theorem integrable_angularCut_delta (f : PairState → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) (ε : ℝ) :
    Integrable (fun z : PairTotals × PairAngles =>
      angularCut f z * deltaApprox ε (z.1.1 - z.1.2)) (totalVolume.prod angularProduct) := by
  let B := {z : PairTotals × PairAngles | ‖z.1.1 - z.1.2‖ < ε}
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have h := (angularCut_regular f hc hs ht).1.integrable_of_hasCompactSupport
    (μ := totalVolume.prod angularProduct) (angularCut_regular f hc hs ht).2
  refine ((h.mul_const ((volume : Measure Four).real (Metric.ball 0 ε))⁻¹).indicator hB).congr
    (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ B
  · have hz' : ‖z.1.1 - z.1.2‖ < ε := hz
    simp only [indicator_of_mem hz, deltaApprox, ite_eq_left hz']
  · have hz' : ¬ ‖z.1.1 - z.1.2‖ < ε := hz
    simp only [indicator_of_notMem hz, deltaApprox, ite_eq_right hz', mul_zero]

private theorem integral_pairSpectral_delta (f : PairState → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) (ε : ℝ) :
    (∫ z, deltaTest f ε z ∂pairSpectral.prod pairSpectral) =
      ∫ x : PairTotals, angularAverage f x * deltaApprox ε (x.1 - x.2) ∂totalVolume := by
  let A := angularProduct
  let μ := fourVolume.restrict futureCone
  let boost := fun z : Four × Angle => boostedRestPair z.1 z.2
  have hm : Measurable boost := measurable_boostedRestPair
  have g : Measurable (deltaTest f ε) := measurable_deltaTest f hc.measurable ε
  have hcone := isOpen_futureCone.measurableSet
  have hsource : (μ.prod μ).prod A = (totalVolume.prod A).restrict
      ((futureCone ×ˢ futureCone) ×ˢ univ) := by
    simp only [← Measure.prod_restrict, Measure.restrict_univ]
    change ((fourVolume.restrict futureCone).prod (fourVolume.restrict futureCone)).prod A = _
    rw [Measure.prod_restrict]
    rfl
  calc
    _ = ∫ z, deltaTest f ε (Prod.map boost boost z) ∂(μ.prod phaseTwo).prod (μ.prod phaseTwo) := by
      rw [pairSpectral_eq_map, Measure.map_prod_map _ _ hm hm,
        integral_map (hm.prodMap hm).aemeasurable g.aestronglyMeasurable]
    _ = ∫ z : PairTotals × PairAngles, deltaTest f ε (independentPairs z) ∂(μ.prod μ).prod A :=
      ((measurePreserving_angularUnshuffle μ).integral_comp'
        (fun z => deltaTest f ε (Prod.map boost boost z))).symm
    _ = ∫ z : PairTotals × PairAngles,
        angularCut f z * deltaApprox ε (z.1.1 - z.1.2) ∂totalVolume.prod A := by
      rw [hsource, ← integral_indicator ((hcone.prod hcone).prod MeasurableSet.univ)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : z.1 ∈ futureCone ×ˢ futureCone
      · rw [indicator_of_mem (mk_mem_prod hz (mem_univ _)), angularCut, indicator_of_mem hz]
        simp only [deltaTest, independentPairs, total_boostedRestPair _ hz.1,
          total_boostedRestPair _ hz.2]
      · have hz' : z ∉ (futureCone ×ˢ futureCone) ×ˢ (univ : Set PairAngles) := fun h => hz h.1
        rw [indicator_of_notMem hz', angularCut, indicator_of_notMem hz, zero_mul]
    _ = _ := by
      rw [integral_prod _ (integrable_angularCut_delta f hc hs ht ε)]
      simp only [angularAverage, integral_mul_const]

private def totalsAddShear : PairTotals ≃ₜ PairTotals where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv z := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem delta_angularAverage_limit (f : PairState → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Tendsto (fun ε => ∫ x : PairTotals, angularAverage f x * deltaApprox ε (x.1 - x.2) ∂totalVolume)
      (𝓝[>] 0) (𝓝 (∫ P : Four, angularAverage f (P, P) ∂fourVolume)) := by
  have hreg := angularAverage_regular f hc hs ht
  let J := angularAverage f ∘ totalsAddShear
  have hJ : Continuous J := hreg.1.comp totalsAddShear.continuous
  have hJc : HasCompactSupport J := hreg.2.comp_homeomorph totalsAddShear
  have hP : MeasurePreserving totalsAddShear.toMeasurableEquiv
      (fourVolume.prod fourVolume) totalVolume :=
    measurePreserving_add_prod fourVolume fourVolume
  have hA (z : PairTotals) : totalsAddShear.toMeasurableEquiv z = (z.1 + z.2, z.2) := rfl
  have hA' (z : PairTotals) : totalsAddShear z = (z.1 + z.2, z.2) := rfl
  have hChange (ε : ℝ) : (∫ x : PairTotals, angularAverage f x * deltaApprox ε (x.1 - x.2) ∂totalVolume) =
      ∫ x : PairTotals, J x * deltaApprox ε x.1 ∂(fourVolume.prod fourVolume) := by
    have h := hP.integral_comp' (fun x => angularAverage f x * deltaApprox ε (x.1 - x.2))
    simpa only [J, Function.comp_apply, hA, hA', add_sub_cancel_right] using h.symm
  simp_rw [hChange]
  have h := delta_product_limit fourVolume J hJ hJc
  simpa only [J, Function.comp_apply, hA', zero_add] using h

private def diagonalTest (f : PairState → ℝ) (z : Four × PairAngles) : ℝ :=
  angularCut f ((z.1, z.1), z.2)

private theorem diagonalTest_integrable (f : PairState → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Integrable (diagonalTest f) (fourVolume.prod angularProduct) := by
  let D := Prod.fst '' (pairTotals '' tsupport f)
  have hD : IsCompact D := (hs.image continuous_pairTotals).image continuous_fst
  have h : Continuous (diagonalTest f) := by
    have hd : Continuous (fun z : Four × PairAngles => ((z.1, z.1), z.2)) := by fun_prop
    exact (angularCut_regular f hc hs ht).1.comp hd
  apply h.integrable_of_hasCompactSupport
  have hk : IsCompact (D ×ˢ (univ : Set PairAngles)) := hD.prod isCompact_univ
  apply hk.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ hk.isClosed
  intro z hz
  refine ⟨?_, mem_univ _⟩
  by_contra hz'
  exact hz (angularCut_eq_zero f (fun hmem => hz' ⟨(z.1, z.1), hmem, rfl⟩))

private theorem pairRestConserving_test (f : PairState → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Integrable f pairRestConservingMeasure ∧
      (∫ z, f z ∂pairRestConservingMeasure) =
        ((2 * Real.pi)^4)⁻¹ * ∫ P : Four, angularAverage f (P, P) ∂fourVolume := by
  have hd := diagonalTest_integrable f hc hs ht
  have hc' := isOpen_futureCone.measurableSet
  have hSource : (fourVolume.prod angularProduct).restrict (futureCone ×ˢ univ) = restDiagonalSource := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have heq (z : Four × PairAngles) (hz : z.1 ∈ futureCone) :
      diagonalTest f z = f (pairConservationMap z) := by
    unfold diagonalTest angularCut
    exact indicator_of_mem (mk_mem_prod hz hz) _
  constructor
  · have hdi := hd.integrableOn (s := futureCone ×ˢ (univ : Set PairAngles))
    rw [IntegrableOn, hSource] at hdi
    have hae : ∀ᵐ z : Four × PairAngles ∂restDiagonalSource, z.1 ∈ futureCone :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hc')
    have hdi' : Integrable (f ∘ pairConservationMap) restDiagonalSource :=
      hdi.congr (hae.mono heq)
    exact ((integrable_map_measure hc.aestronglyMeasurable
      measurable_pairConservationMap.aemeasurable).mpr hdi').smul_measure ENNReal.ofReal_ne_top
  · rw [pairRestConservingMeasure, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (((2 * Real.pi)^4)⁻¹ : ℝ)),
      integral_map measurable_pairConservationMap.aemeasurable hc.aestronglyMeasurable]
    congr 1
    calc
      _ = ∫ z : Four × PairAngles, diagonalTest f z ∂fourVolume.prod angularProduct := by
        rw [← hSource, ← integral_indicator (hc'.prod MeasurableSet.univ)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z.1 ∈ futureCone
        · exact (indicator_of_mem (mk_mem_prod hz (mem_univ _)) _).trans (heq z hz).symm
        · have hz' : z ∉ futureCone ×ˢ (univ : Set PairAngles) := fun h => hz h.1
          have hd' : (z.1, z.1) ∉ futureCone ×ˢ futureCone := fun h => hz h.1
          rw [indicator_of_notMem hz', diagonalTest, angularCut, indicator_of_notMem hd']
      _ = _ := by
        rw [integral_prod _ hd]
        rfl

/-- The explicit common-total measure has the required normalized coarea limits. -/
theorem pairRestConservingMeasure_spec : Conservation pairRestConservingMeasure := by
  refine ⟨ae_pairRestConservingMeasure, ?_⟩
  intro f hc hs ht
  obtain ⟨hi, hdiag⟩ := pairRestConserving_test f hc hs ht
  refine ⟨hi, ?_⟩
  simp_rw [coarea_weight_integral f ht, integral_pairSpectral_delta f hc hs ht]
  rw [hdiag]
  exact (delta_angularAverage_limit f hc hs ht).const_mul _

/-- The canonical conserving measure equals the normalized common-total
pushforward with independent rest angles for each pair. -/
theorem conservingMeasure_two_two_eq_pairRest :
    conservingMeasure 2 2 = pairRestConservingMeasure :=
  conservation_unique (conservingMeasure_spec 2 2) pairRestConservingMeasure_spec

end QG.Scalar.Scattering
