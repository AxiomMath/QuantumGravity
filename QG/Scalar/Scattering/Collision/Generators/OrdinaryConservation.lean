import QG.Scalar.Scattering.Collision.Generators.OrdinaryRestCoordinates
import QG.Scalar.Scattering.PhaseSpace.MeasureSymmetry
import QG.Scalar.Scattering.PhaseSpace.Delta

/-! Identification of common-total coarea with independent unit-rest shapes
for every pair of active occupations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxHeartbeats 600000
namespace QG.Scalar.Scattering
open ScalarModel

variable {a b : ℕ}

private abbrev State (a b : ℕ) := Shell (2+a) × Shell (2+b)
private abbrev Shapes (a b : ℕ) := RestShapes a × RestShapes b
private abbrev Totals := Four × Four
private abbrev shapeVolume (a b : ℕ) : Measure (Shapes a b) := (restShapeVolume a).prod (restShapeVolume b)
private abbrev fourVolume : Measure Four := volume
private abbrev totalVolume : Measure Totals := fourVolume.prod fourVolume

local instance : fourVolume.IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)

local instance : IsFiniteMeasureOnCompacts totalVolume :=
  Measure.prod.instIsFiniteMeasureOnCompacts fourVolume fourVolume

local instance : IsFiniteMeasureOnCompacts (totalVolume.prod (shapeVolume a b)) :=
  Measure.prod.instIsFiniteMeasureOnCompacts totalVolume (shapeVolume a b)

local instance : IsFiniteMeasureOnCompacts (fourVolume.prod (shapeVolume a b)) :=
  Measure.prod.instIsFiniteMeasureOnCompacts fourVolume (shapeVolume a b)

private def totals (z : State a b) : Totals := (total z.1, total z.2)

private theorem continuous_totals : Continuous (totals (a := a) (b := b)) := by
  unfold totals total nullVec
  fun_prop

private def independentShells (z : Totals × Shapes a b) : State a b :=
  (restShellAt (z.1.1, z.2.1), restShellAt (z.1.2, z.2.2))

private theorem measurable_independentShells : Measurable (independentShells (a := a) (b := b)) :=
  ((measurable_restShellAt a).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((measurable_restShellAt b).comp (measurable_fst.snd.prodMk measurable_snd.snd))

private theorem totals_independentShells {z : Totals × Shapes a b}
    (hz : z.1 ∈ futureCone ×ˢ futureCone) : totals (independentShells z) = z.1 :=
  Prod.ext (total_restShellAt hz.1) (total_restShellAt hz.2)

private def shapeCut (f : State a b → ℝ) (z : Totals × Shapes a b) : ℝ :=
  (futureCone ×ˢ futureCone).indicator (fun _ => f (independentShells z)) z.1

private theorem shapeCut_eq_zero (f : State a b → ℝ) {z : Totals × Shapes a b}
    (hz : z.1 ∉ totals '' tsupport f) : shapeCut f z = 0 := by
  by_cases h : z.1 ∈ futureCone ×ˢ futureCone
  · rw [shapeCut, indicator_of_mem h]
    by_contra hn
    exact hz ⟨independentShells z, subset_tsupport f hn, totals_independentShells h⟩
  · exact indicator_of_notMem h _

private theorem shapeCut_regular (f : State a b → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Continuous (shapeCut f) ∧ HasCompactSupport (shapeCut f) := by
  let K := totals '' tsupport f
  have hK : IsCompact K := hs.image continuous_totals
  have hKC : K ⊆ futureCone ×ˢ futureCone := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨future_total_of_massShell (ht z hz).1, future_total_of_massShell (ht z hz).2⟩
  have hC : IsOpen (futureCone ×ˢ futureCone) := isOpen_futureCone.prod isOpen_futureCone
  constructor
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.1 ∈ futureCone ×ˢ futureCone
    · have ha₁ : Continuous (fun y : Totals × Shapes a b => (y.1.1, y.2.1)) := by fun_prop
      have ha₂ : Continuous (fun y : Totals × Shapes a b => (y.1.2, y.2.2)) := by fun_prop
      have h₁ := (continuousAt_restShellAt (z := (z.1.1, z.2.1)) hz.1).comp_of_eq
        (ha₁.continuousAt (x := z)) rfl
      have h₂ := (continuousAt_restShellAt (z := (z.1.2, z.2.2)) hz.2).comp_of_eq
        (ha₂.continuousAt (x := z)) rfl
      have hc' : ContinuousAt (fun y => f (independentShells y)) z :=
        hc.continuousAt.comp (h₁.prodMk h₂)
      apply hc'.congr
      filter_upwards [(hC.preimage continuous_fst).mem_nhds hz] with y hy
      exact (indicator_of_mem hy (fun _ => f (independentShells y))).symm
    · have hh : z ∈ Prod.fst ⁻¹' Kᶜ := fun h => hz (hKC h)
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hh] with y hy
      exact (shapeCut_eq_zero f hy).symm
  · have hcompact : IsCompact (K ×ˢ (univ : Set (Shapes a b))) := hK.prod isCompact_univ
    apply hcompact.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hcompact.isClosed
    intro z hz
    exact ⟨by_contra fun hz' => hz (shapeCut_eq_zero f hz'), mem_univ _⟩

private def massWeight (a b : ℕ) (x : Totals) : ℝ :=
  invariantMass x.1 ^ (2*a) * invariantMass x.2 ^ (2*b)

private theorem continuous_massWeight (a b : ℕ) : Continuous (massWeight a b) := by
  unfold massWeight invariantMass minkowski
  fun_prop

private def weightedTest (f : State a b → ℝ) (z : Totals × Shapes a b) : ℝ :=
  massWeight a b z.1 * shapeCut f z

private theorem weightedTest_regular (f : State a b → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Continuous (weightedTest f) ∧ HasCompactSupport (weightedTest f) := by
  obtain ⟨hC, hK⟩ := shapeCut_regular f hc hs ht
  exact ⟨((continuous_massWeight a b).comp continuous_fst).mul hC, hK.mul_left⟩

private def shapeAverage (f : State a b → ℝ) (x : Totals) : ℝ :=
  ∫ z, weightedTest f (x, z) ∂shapeVolume a b

private theorem shapeAverage_regular (f : State a b → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Continuous (shapeAverage f) ∧ HasCompactSupport (shapeAverage f) := by
  have hK := hs.image continuous_totals
  constructor
  · change Continuous (fun x : Totals => ∫ z, weightedTest f (x, z) ∂shapeVolume a b)
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := shapeVolume a b)
        (f := fun x z => weightedTest f (x, z)) (weightedTest_regular f hc hs ht).1 isCompact_univ)
  · apply hK.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra hz
    apply hx
    simp only [shapeAverage, weightedTest, shapeCut_eq_zero f (z := (x, _)) hz, mul_zero, integral_zero]

private def shapeUnshuffle : (Totals × Shapes a b) ≃ᵐ (Four × RestShapes a) × (Four × RestShapes b) where
  toEquiv := Equiv.prodProdProdComm Four Four (RestShapes a) (RestShapes b)
  measurable_toFun := by
    change Measurable (fun z : Totals × Shapes a b => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : (Four × RestShapes a) × (Four × RestShapes b) =>
      ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    fun_prop

private theorem measurePreserving_shapeUnshuffle (μ ν : Measure Four) [SFinite μ] [SFinite ν] :
    MeasurePreserving (shapeUnshuffle (a := a) (b := b)) ((μ.prod ν).prod (shapeVolume a b))
      ((μ.prod (restShapeVolume a)).prod (ν.prod (restShapeVolume b))) := by
  let α := restShapeVolume a
  let β := restShapeVolume b
  have hα : SFinite α := inferInstanceAs (SFinite (restShapeVolume a))
  have hβ : SFinite β := inferInstanceAs (SFinite (restShapeVolume b))
  have hνα : SFinite (ν.prod α) := Measure.prod.instSFinite
  have hαν : SFinite (α.prod ν) := Measure.prod.instSFinite
  have hναβ : SFinite ((ν.prod α).prod β) := Measure.prod.instSFinite
  have hανβ : SFinite ((α.prod ν).prod β) := Measure.prod.instSFinite
  have e₁ := measurePreserving_prodAssoc μ ν (α.prod β)
  have e₂ := (MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc ν α β).symm MeasurableEquiv.prodAssoc)
  have e₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := α)).prod (MeasurePreserving.id β))
  have e₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc α ν β)
  have e₅ := (measurePreserving_prodAssoc μ α (ν.prod β)).symm MeasurableEquiv.prodAssoc
  exact e₅.comp (e₄.comp (e₃.comp (e₂.comp e₁)))

private def deltaTest (f : State a b → ℝ) (ε : ℝ) (z : State a b) : ℝ :=
  f z * deltaApprox ε (total z.1 - total z.2)

private theorem coarea_weight_integral (f : State a b → ℝ) (ε : ℝ) :
    (∫ z, f z * (2 * Real.pi) ^ 4 * onShell z.1 * onShell z.2 *
      deltaApprox ε (total z.1 - total z.2)) =
      ((2 * Real.pi)^4)⁻¹ * ∫ z, deltaTest f ε z ∂(occupationSpectralMeasure a).prod (occupationSpectralMeasure b) := by
  have hw (n : ℕ) : Measurable (fun p : Shell (2+n) => ENNReal.ofReal ((2*Real.pi)^4 * onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  have hww : Measurable (fun z : State a b =>
    ENNReal.ofReal ((2*Real.pi)^4 * onShell z.1) * ENNReal.ofReal ((2*Real.pi)^4 * onShell z.2)) :=
    ((hw a).comp measurable_fst).mul ((hw b).comp measurable_snd)
  rw [occupationSpectralMeasure, occupationSpectralMeasure, prod_withDensity (hw a) (hw b),
    integral_withDensity_eq_integral_toReal_smul hww
      (Eventually.of_forall fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hpow : 0 ≤ (2 * Real.pi)^4 := by positivity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hpow (onShell_nonneg _)),
    smul_eq_mul, deltaTest]
  field_simp [Real.pi_ne_zero]

private theorem integrable_weightedTest_delta (f : State a b → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f) (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) (ε : ℝ) :
    Integrable (fun z : Totals × Shapes a b =>
      weightedTest f z * deltaApprox ε (z.1.1 - z.1.2)) (totalVolume.prod (shapeVolume a b)) := by
  let B := {z : Totals × Shapes a b | ‖z.1.1 - z.1.2‖ < ε}
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have h := (weightedTest_regular f hc hs ht).1.integrable_of_hasCompactSupport
    (μ := totalVolume.prod (shapeVolume a b)) (weightedTest_regular f hc hs ht).2
  refine ((h.mul_const ((volume : Measure Four).real (Metric.ball 0 ε))⁻¹).indicator hB).congr
    (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ B
  · have hz' : ‖z.1.1 - z.1.2‖ < ε := hz
    simp only [indicator_of_mem hz, deltaApprox, ite_eq_left hz']
  · have hz' : ¬ ‖z.1.1 - z.1.2‖ < ε := hz
    simp only [indicator_of_notMem hz, deltaApprox, ite_eq_right hz', mul_zero]

private theorem integral_spectral_delta (f : State a b → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) (ε : ℝ) :
    (∫ z, deltaTest f ε z ∂(occupationSpectralMeasure a).prod (occupationSpectralMeasure b)) =
      ∫ x : Totals, shapeAverage f x * deltaApprox ε (x.1 - x.2) ∂totalVolume := by
  let A := shapeVolume a b
  let μ := fourVolume.restrict futureCone
  have hcone := isOpen_futureCone.measurableSet
  have hm : Measurable (deltaTest f ε) := by
    have h : Measurable (fun z : State a b => total z.1 - total z.2) := by
      unfold total nullVec
      fun_prop
    exact hc.measurable.mul ((measurable_deltaApprox ε).comp h)
  let w (z : Totals) := restFibreWeight a z.1 * restFibreWeight b z.2
  have hw : Measurable w :=
    ((measurable_restFibreWeight a).comp measurable_fst).mul
      ((measurable_restFibreWeight b).comp measurable_snd)
  have hw' : ∀ z, w z ≠ ⊤ := fun z =>
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hsource : ((restTotalMeasure a).prod (restTotalMeasure b)).prod A =
      ((totalVolume.prod A).restrict ((futureCone ×ˢ futureCone) ×ˢ univ)).withDensity
        (fun z => w z.1) := by
    rw [restTotalMeasure, restTotalMeasure, prod_withDensity (measurable_restFibreWeight a)
      (measurable_restFibreWeight b)]
    change ((μ.prod μ).withDensity w).prod A = _
    rw [prod_withDensity_left hw]
    congr 1
    simp only [← Measure.prod_restrict, Measure.restrict_univ, μ]
  have hW : Measurable (fun z : Totals × Shapes a b => w z.1) := hw.comp measurable_fst
  calc
    _ = ∫ z, deltaTest f ε (Prod.map restShellAt restShellAt z)
        ∂((restTotalMeasure a).prod (restShapeVolume a)).prod
          ((restTotalMeasure b).prod (restShapeVolume b)) := by
      rw [occupationSpectralMeasure_eq_map_rest, occupationSpectralMeasure_eq_map_rest,
        Measure.map_prod_map _ _ (measurable_restShellAt a) (measurable_restShellAt b),
        integral_map ((measurable_restShellAt a).prodMap (measurable_restShellAt b)).aemeasurable
          hm.aestronglyMeasurable]
    _ = ∫ z : Totals × Shapes a b, deltaTest f ε (independentShells z)
        ∂((restTotalMeasure a).prod (restTotalMeasure b)).prod A :=
      ((measurePreserving_shapeUnshuffle (restTotalMeasure a) (restTotalMeasure b)).integral_comp'
        (fun z => deltaTest f ε (Prod.map restShellAt restShellAt z))).symm
    _ = ∫ z : Totals × Shapes a b, weightedTest f z * deltaApprox ε (z.1.1 - z.1.2)
        ∂totalVolume.prod A := by
      rw [hsource, integral_withDensity_eq_integral_toReal_smul hW
        (Eventually.of_forall fun z => (hw' z.1).lt_top),
        ← integral_indicator ((hcone.prod hcone).prod MeasurableSet.univ)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : z.1 ∈ futureCone ×ˢ futureCone
      · have he := totals_independentShells (z := z) hz
        rw [indicator_of_mem (mk_mem_prod hz (mem_univ _)), weightedTest, shapeCut, indicator_of_mem hz]
        simp only [deltaTest, show total (independentShells z).1 = z.1.1 from congrArg Prod.fst he,
          show total (independentShells z).2 = z.1.2 from congrArg Prod.snd he,
          w, restFibreWeight, massWeight, ENNReal.toReal_mul,
          smul_eq_mul, mul_assoc]
        have h₁ : 0 ≤ invariantMass z.1.1 ^ (2*a) := pow_nonneg (Real.sqrt_nonneg _) _
        have h₂ : 0 ≤ invariantMass z.1.2 ^ (2*b) := pow_nonneg (Real.sqrt_nonneg _) _
        rw [ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂]
      · have hz' : z ∉ (futureCone ×ˢ futureCone) ×ˢ (univ : Set (Shapes a b)) := fun h => hz h.1
        rw [indicator_of_notMem hz', weightedTest, shapeCut, indicator_of_notMem hz, mul_zero, zero_mul]
    _ = _ := by
      rw [integral_prod _ (integrable_weightedTest_delta f hc hs ht ε)]
      simp only [shapeAverage, integral_mul_const]

private def totalsAddShear : Totals ≃ₜ Totals where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv z := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem delta_shapeAverage_limit (f : State a b → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Tendsto (fun ε => ∫ x : Totals, shapeAverage f x * deltaApprox ε (x.1 - x.2) ∂totalVolume)
      (𝓝[>] 0) (𝓝 (∫ P : Four, shapeAverage f (P, P) ∂fourVolume)) := by
  have hreg := shapeAverage_regular f hc hs ht
  let J := shapeAverage f ∘ totalsAddShear
  have hJ : Continuous J := hreg.1.comp totalsAddShear.continuous
  have hJc : HasCompactSupport J := hreg.2.comp_homeomorph totalsAddShear
  have hP : MeasurePreserving totalsAddShear.toMeasurableEquiv totalVolume totalVolume :=
    measurePreserving_add_prod fourVolume fourVolume
  have hA (z : Totals) : totalsAddShear.toMeasurableEquiv z = (z.1 + z.2, z.2) := rfl
  have hA' (z : Totals) : totalsAddShear z = (z.1 + z.2, z.2) := rfl
  have hChange (ε : ℝ) : (∫ x : Totals, shapeAverage f x * deltaApprox ε (x.1 - x.2) ∂totalVolume) =
      ∫ x : Totals, J x * deltaApprox ε x.1 ∂totalVolume := by
    have h := hP.integral_comp' (fun x => shapeAverage f x * deltaApprox ε (x.1 - x.2))
    simpa only [J, Function.comp_apply, hA, hA', add_sub_cancel_right] using h.symm
  simp_rw [hChange]
  have h := delta_product_limit fourVolume J hJ hJc
  simpa only [J, Function.comp_apply, hA', zero_add] using h

def ordinaryDiagonalMap (z : Four × Shapes a b) : State a b :=
  independentShells ((z.1, z.1), z.2)

theorem measurable_ordinaryDiagonalMap : Measurable (ordinaryDiagonalMap (a := a) (b := b)) :=
  measurable_independentShells.comp ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd)

private def diagonalWeight (a b : ℕ) (z : Four) :=
  restFibreWeight a z * restFibreWeight b z

private theorem measurable_diagonalWeight : Measurable (diagonalWeight a b) :=
  (measurable_restFibreWeight a).mul (measurable_restFibreWeight b)

private theorem diagonalWeight_lt_top (P : Four) : diagonalWeight a b P < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private def diagonalSource (a b : ℕ) : Measure (Four × Shapes a b) :=
  ((fourVolume.restrict futureCone).withDensity (diagonalWeight a b)).prod (shapeVolume a b)

/-- The conserving phase-space measure at arbitrary incoming and outgoing
occupations, with the diagonal total normalization from `Conservation`. -/
def ordinaryDiagonalMeasure (a b : ℕ) : Measure (State a b) :=
  ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) • Measure.map ordinaryDiagonalMap (diagonalSource a b)

private theorem diagonalSource_eq (a b : ℕ) :
    diagonalSource a b =
      ((fourVolume.prod (shapeVolume a b)).restrict (futureCone ×ˢ univ)).withDensity
        (fun z => diagonalWeight a b z.1) := by
  rw [diagonalSource, prod_withDensity_left measurable_diagonalWeight, ← Measure.prod_restrict,
    Measure.restrict_univ]

private theorem ae_ordinaryDiagonalMeasure :
    ∀ᵐ z ∂ordinaryDiagonalMeasure a b,
      massShell z.1 ∧ massShell z.2 ∧ total z.1 = total z.2 := by
  have hP : ∀ᵐ z : Four × Shapes a b ∂diagonalSource a b, z.1 ∈ futureCone :=
    Measure.quasiMeasurePreserving_fst.ae
      ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem isOpen_futureCone.measurableSet))
  have hq : ∀ᵐ z : Four × Shapes a b ∂diagonalSource a b, massShell z.2.1.val ∧ massShell z.2.2.val :=
    Measure.quasiMeasurePreserving_snd.ae <|
      (Measure.quasiMeasurePreserving_fst.ae (ae_restShapeVolume_massShell a)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restShapeVolume_massShell b))
  have he : ∀ᵐ z : Four × Shapes a b ∂diagonalSource a b,
      massShell (ordinaryDiagonalMap z).1 ∧ massShell (ordinaryDiagonalMap z).2 ∧
        total (ordinaryDiagonalMap z).1 = total (ordinaryDiagonalMap z).2 := by
    filter_upwards [hP, hq] with z hz hq'
    exact ⟨massShell_restShellAt (z := (z.1, z.2.1)) hz hq'.1,
      massShell_restShellAt (z := (z.1, z.2.2)) hz hq'.2,
      (total_restShellAt (z := (z.1, z.2.1)) hz).trans
        (total_restShellAt (z := (z.1, z.2.2)) hz).symm⟩
  have ht : Measurable (totals (a := a) (b := b)) := continuous_totals.measurable
  have hs : MeasurableSet {z : State a b | massShell z.1 ∧ massShell z.2 ∧ total z.1 = total z.2} :=
    (isOpen_massShell.measurableSet.preimage measurable_fst).inter
      ((isOpen_massShell.measurableSet.preimage measurable_snd).inter
        (measurableSet_eq_fun ht.fst ht.snd))
  exact Measure.ae_smul_measure ((ae_map_iff measurable_ordinaryDiagonalMap.aemeasurable hs).mpr he) _

private def diagonalTest (f : State a b → ℝ) (z : Four × Shapes a b) : ℝ :=
  weightedTest f ((z.1, z.1), z.2)

private theorem diagonalTest_integrable (f : State a b → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f) (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Integrable (diagonalTest f) (fourVolume.prod (shapeVolume a b)) := by
  let D := Prod.fst '' (totals '' tsupport f)
  have hD : IsCompact D := (hs.image continuous_totals).image continuous_fst
  have h : Continuous (diagonalTest f) := by
    have hd : Continuous (fun z : Four × Shapes a b => ((z.1, z.1), z.2)) := by fun_prop
    exact (weightedTest_regular f hc hs ht).1.comp hd
  apply h.integrable_of_hasCompactSupport
  have hk : IsCompact (D ×ˢ (univ : Set (Shapes a b))) := hD.prod isCompact_univ
  apply hk.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ hk.isClosed
  intro z hz
  refine ⟨?_, mem_univ _⟩
  by_contra hz'
  apply hz
  unfold diagonalTest weightedTest
  rw [shapeCut_eq_zero f (fun hmem => hz' ⟨(z.1, z.1), hmem, rfl⟩), mul_zero]

private theorem diagonalTest_eq (f : State a b → ℝ) (z : Four × Shapes a b) (hz : z.1 ∈ futureCone) :
    diagonalTest f z = (diagonalWeight a b z.1).toReal • f (ordinaryDiagonalMap z) := by
  unfold diagonalTest weightedTest shapeCut ordinaryDiagonalMap
  rw [indicator_of_mem (mk_mem_prod hz hz)]
  have h₁ : 0 ≤ invariantMass z.1 ^ (2*a) := pow_nonneg (Real.sqrt_nonneg _) _
  have h₂ : 0 ≤ invariantMass z.1 ^ (2*b) := pow_nonneg (Real.sqrt_nonneg _) _
  simp only [diagonalWeight, restFibreWeight, massWeight, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂, smul_eq_mul]

private theorem ordinaryDiagonal_test (f : State a b → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Integrable f (ordinaryDiagonalMeasure a b) ∧
      (∫ z, f z ∂ordinaryDiagonalMeasure a b) =
        ((2 * Real.pi)^4)⁻¹ * ∫ P : Four, shapeAverage f (P, P) ∂fourVolume := by
  have hd := diagonalTest_integrable f hc hs ht
  have hc' := isOpen_futureCone.measurableSet.prod (MeasurableSet.univ : MeasurableSet (univ : Set (Shapes a b)))
  have hW : Measurable (fun z : Four × Shapes a b => diagonalWeight a b z.1) :=
    measurable_diagonalWeight.comp measurable_fst
  refine ⟨?_, ?_⟩
  · have hdi := hd.integrableOn (s := futureCone ×ˢ (univ : Set (Shapes a b)))
    have hdi' : Integrable (fun z : Four × Shapes a b =>
        (diagonalWeight a b z.1).toReal • f (ordinaryDiagonalMap z))
        ((fourVolume.prod (shapeVolume a b)).restrict (futureCone ×ˢ univ)) :=
      hdi.congr ((ae_restrict_mem hc').mono fun z hz => diagonalTest_eq f z hz.1)
    rw [ordinaryDiagonalMeasure]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply (integrable_map_measure hc.aestronglyMeasurable measurable_ordinaryDiagonalMap.aemeasurable).mpr
    rw [diagonalSource_eq]
    apply (integrable_withDensity_iff hW (Eventually.of_forall fun z => diagonalWeight_lt_top z.1)).mpr
    simpa only [Function.comp_apply, smul_eq_mul, mul_comm] using hdi'
  · rw [ordinaryDiagonalMeasure, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (((2 * Real.pi)^4)⁻¹ : ℝ)),
      integral_map measurable_ordinaryDiagonalMap.aemeasurable hc.aestronglyMeasurable]
    congr 1
    calc
      _ = ∫ z : Four × Shapes a b, diagonalTest f z ∂fourVolume.prod (shapeVolume a b) := by
        rw [diagonalSource_eq, integral_withDensity_eq_integral_toReal_smul
          hW
          (Eventually.of_forall fun z => diagonalWeight_lt_top z.1), ← integral_indicator hc']
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z.1 ∈ futureCone
        · exact (indicator_of_mem (mk_mem_prod hz (mem_univ _)) _).trans (diagonalTest_eq f z hz).symm
        · have hz' : z ∉ futureCone ×ˢ (univ : Set (Shapes a b)) := fun h => hz h.1
          have hd' : (z.1, z.1) ∉ futureCone ×ˢ futureCone := fun h => hz h.1
          rw [indicator_of_notMem hz', diagonalTest, weightedTest, shapeCut, indicator_of_notMem hd', mul_zero]
      _ = _ := by rw [integral_prod _ hd]; rfl

theorem ordinaryDiagonalMeasure_spec (a b : ℕ) : Conservation (ordinaryDiagonalMeasure a b) := by
  refine ⟨ae_ordinaryDiagonalMeasure, ?_⟩
  intro f hc hs ht
  obtain ⟨hi, hdiag⟩ := ordinaryDiagonal_test f hc hs ht
  refine ⟨hi, ?_⟩
  simp_rw [coarea_weight_integral f, integral_spectral_delta f hc hs ht]
  rw [hdiag]
  exact (delta_shapeAverage_limit f hc hs ht).const_mul _

theorem packets_measure_eq_ordinaryDiagonal {c : Constants} {x : Realized c}
    (p : Packets x) (a b : ℕ) : p.measure (2+a) (2+b) = ordinaryDiagonalMeasure a b :=
  conservation_unique (p.coarea _ _ (by omega) (by omega)) (ordinaryDiagonalMeasure_spec a b)

def conservingNormalization : ℝ≥0∞ := ENNReal.ofReal (((2 * Real.pi)^4)⁻¹)

theorem lintegral_packets_measure_incoming {c : Constants} {x : Realized c}
    (p : Packets x) (a b : ℕ) {F : Shell (2+a) × Shell (2+b) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂p.measure (2+a) (2+b)) =
      conservingNormalization * ∫⁻ u, ∫⁻ v, F (u, v) ∂occupationFibreMeasure b (total u)
        ∂occupationSpectralMeasure a := by
  rw [packets_measure_eq_ordinaryDiagonal, ordinaryDiagonalMeasure, lintegral_smul_measure,
    lintegral_map hF measurable_ordinaryDiagonalMap]
  let G (z : Four × Shell (2+a)) := ∫⁻ v, F (z.2, v) ∂occupationFibreMeasure b z.1
  have htest : Measurable (fun z : (Four × Shell (2+a)) × Shell (2+b) => F (z.1.2, z.2)) :=
    hF.comp (measurable_fst.snd.prodMk measurable_snd)
  have hG : Measurable G := by
    change Measurable (fun z : Four × Shell (2+a) => ∫⁻ v, F (z.2, v) ∂occupationFibreMeasure b z.1)
    convert measurable_occupationFibreIntegral_param b measurable_fst htest using 1
    funext z
    exact lintegral_occupationFibreMeasure b z.1 (hF.comp (measurable_prodMk_left (x := z.2)))
  congr 1
  change _ = ∫⁻ u, G (total u, u) ∂occupationSpectralMeasure a
  rw [lintegral_occupationSpectralMeasure_total a hG]
  change (∫⁻ z, F (ordinaryDiagonalMap z) ∂diagonalSource a b) = _
  have hdiag : Measurable (fun z : Four × Shapes a b => F (ordinaryDiagonalMap z)) :=
    hF.comp measurable_ordinaryDiagonalMap
  rw [diagonalSource, lintegral_prod _ hdiag.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_diagonalWeight hdiag.lintegral_prod_right',
    ← lintegral_indicator isOpen_futureCone.measurableSet]
  refine lintegral_congr fun P => ?_
  by_cases hP : P ∈ futureCone
  · have hGP : Measurable (fun u : Shell (2+a) => G (P, u)) :=
      hG.comp (measurable_prodMk_left (x := P))
    rw [indicator_of_mem hP, ← lintegral_occupationFibreMeasure a P hGP,
      lintegral_occupationFibreMeasure_restShape a hP hGP]
    have hG' (q : RestShapes a) : G (P, restShellAt (P, q)) =
        restFibreWeight b P * ∫⁻ v : RestShapes b, F (restShellAt (P, q), restShellAt (P, v))
          ∂restShapeVolume b := by
      exact lintegral_occupationFibreMeasure_restShape b hP
        (hF.comp (measurable_prodMk_left (x := restShellAt (P, q))))
    simp_rw [hG', lintegral_const_mul' _ _ (restFibreWeight_ne_top b P)]
    have hprod : Measurable (fun q : RestShapes a × RestShapes b =>
        F (ordinaryDiagonalMap (P, q))) :=
      (hF.comp measurable_ordinaryDiagonalMap).comp (measurable_prodMk_left (x := P))
    change diagonalWeight a b P * (∫⁻ z, F (ordinaryDiagonalMap (P, z)) ∂(restShapeVolume a).prod (restShapeVolume b)) = _
    rw [lintegral_prod _ hprod.aemeasurable]
    simp only [ordinaryDiagonalMap, independentShells, diagonalWeight, mul_assoc]
  · rw [indicator_of_notMem hP]
    exact (occupationFibreIntegral_eq_zero_outside a hP _).symm

theorem lintegral_packets_measure_outgoing {c : Constants} {x : Realized c}
    (p : Packets x) (a b : ℕ) {F : Shell (2+a) × Shell (2+b) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂p.measure (2+a) (2+b)) =
      conservingNormalization * ∫⁻ v, ∫⁻ u, F (u, v) ∂occupationFibreMeasure a (total v)
        ∂occupationSpectralMeasure b := by
  have he := conservation_swap_preserving (p.coarea (2+a) (2+b) (by omega) (by omega))
    (p.coarea (2+b) (2+a) (by omega) (by omega))
  rw [← he.lintegral_comp hF]
  exact lintegral_packets_measure_incoming p b a (hF.comp measurable_swap)

end QG.Scalar.Scattering
