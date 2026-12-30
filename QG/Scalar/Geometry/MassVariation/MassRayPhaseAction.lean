import QG.Scalar.Geometry.MassVariation.MassRayStrongAction
import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Scalar.Geometry.MassVariation.MassRayUniformBoundedComposition

/-! The canonical integral on the completed free and auxiliary variables. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff ENNReal Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private boundedFieldToLpTop from QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition
open private integrable_bounded_coefficient from QG.Scalar.Geometry.Dirichlet.FieldFinite

private def phaseValueField (L : FieldInput →L[ℝ] ScalarCompletion 2) : FieldInput →L[ℝ] BoundedField :=
  scalarDerivativeBCF [] (by simp) ∘L L

private def spatialEntry (i j : Axis) : ℝ →L[ℝ] ValueCoordinates :=
  ContinuousLinearMap.inl ℝ (Axis → Axis → ℝ) _ ∘L
    ContinuousLinearMap.single ℝ (fun _ : Axis => Axis → ℝ) i ∘L
    ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) j

private def lapseEntry : ℝ →L[ℝ] ValueCoordinates :=
  ContinuousLinearMap.inr ℝ (Axis → Axis → ℝ) _ ∘L ContinuousLinearMap.inl ℝ ℝ (Axis → ℝ)

private def shiftEntry (i : Axis) : ℝ →L[ℝ] ValueCoordinates :=
  ContinuousLinearMap.inr ℝ (Axis → Axis → ℝ) _ ∘L ContinuousLinearMap.inr ℝ ℝ (Axis → ℝ) ∘L
    ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) i

private def phaseValueCoordinatesLinear (c : Constants) :
    FieldInput →L[ℝ] (Space3 →ᵇ ValueCoordinates) :=
  (∑ i, ∑ j, (spatialEntry i j).compLeftContinuousBounded Space3 ∘L
    phaseValueField (metricInput c i j)) +
  lapseEntry.compLeftContinuousBounded Space3 ∘L phaseValueField lapseInput +
  ∑ i, (shiftEntry i).compLeftContinuousBounded Space3 ∘L phaseValueField (shiftInput i)

private def phaseValueCoordinates (c : Constants) (p : FieldInput) : Space3 →ᵇ ValueCoordinates :=
  BoundedContinuousFunction.const Space3 ((fun i j => kr i j), 0, 0) +
    phaseValueCoordinatesLinear c p

private theorem phaseValueCoordinates_contDiff (c : Constants) :
    ContDiff ℝ ∞ (phaseValueCoordinates c) :=
  contDiff_const.add (phaseValueCoordinatesLinear c).contDiff

private theorem phaseValueCoordinates_apply (c : Constants) (p : FieldInput) (x : Space3) :
    phaseValueCoordinates c p x = (fieldValues c p x).coords := by
  classical
  simp only [phaseValueCoordinates, phaseValueCoordinatesLinear, add_apply, sum_apply,
    BoundedContinuousFunction.const_apply,
    BoundedContinuousFunction.add_apply, BoundedContinuousFunction.sum_apply,
    ContinuousLinearMap.compLeftContinuousBounded_apply, phaseValueField, scalarValue, fieldValues,
    DensityValues.coords, spatialEntry, lapseEntry, shiftEntry,
    ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.single_apply]
  ext a b <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

/-- An extension with uniformly bounded derivatives on each bounded ball.
A single Cⁿ extension of the canonical integral in the completed
phase and auxiliary variables, including mixed free and auxiliary
directions. It agrees with the first-order action at smooth finite
inputs with determinant in the prescribed interval. -/
theorem phaseAction_uniform_on_det_range (c : Constants) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (n : ℕ) : ∃ F : FieldInput → ℝ, ContDiff ℝ n F ∧
      (∀ R : ℝ, UniformFrechetBounds n (Metric.ball 0 R) (fun _ : Unit => F)) ∧
      ∀ (y : Amp) (p : Auxiliary 2), SmoothEnergy y →
        Energy.RegularPoint c y (realizeAux p) → Energy.finite c y 0 (realizeAux p) →
        (∀ x, m ≤ (fieldValues c (coordinates 2 y,p) x).metric.det ∧
          (fieldValues c (coordinates 2 y,p) x).metric.det ≤ M) →
        F (coordinates 2 y,p) = Energy.action c y 0 (realizeAux p) := by
  classical
  choose G hG hGref using fun i j => rateEntry_smooth_extension c i j hm hM
  let C (i j : RateIndex) (p : FieldInput) :=
    boundedComposition (G i j) ((hG i j 0).continuous) (phaseValueCoordinates c p)
  let D (i : RateIndex) : FieldInput →L[ℝ] RealL2 := rateValue ∘L fieldRate c i
  let L (i j : RateIndex) (p : FieldInput) : Lp ℝ ∞ (volume : Measure Space3) :=
    (C i j p).memLp_top.toLp _
  let mult := ContinuousLinearMap.mul ℝ ℝ
  let T (i j : RateIndex) (p : FieldInput) : ℝ :=
    mult.lpPairing volume 2 2 (mult.holderL volume ∞ 2 2 (L i j p) (D i p)) (D j p)
  have hT (i j : RateIndex) : ContDiff ℝ n (T i j) := by
    have hc : ContDiff ℝ n (C i j) := (boundedComposition_contDiff (hG i j) n).comp
      ((phaseValueCoordinates_contDiff c).of_le (by simp))
    have hl := boundedFieldToLpTop.contDiff.comp hc
    have hm₁ := (mult.holderL volume ∞ 2 2).contDiff.comp hl
    have hm₂ := hm₁.clm_apply (D i).contDiff
    exact ((mult.lpPairing volume 2 2).contDiff.comp hm₂).clm_apply (D j).contDiff
  refine ⟨fun p => ∑ i, ∑ j, T i j p,
    ContDiff.sum (fun i _ => ContDiff.sum fun j _ => hT i j), ?_, ?_⟩
  · intro R
    let U := Metric.ball (0 : FieldInput) R
    have hU : UniqueDiffOn ℝ U := Metric.isOpen_ball.uniqueDiffOn
    have hValues : UniformFrechetBounds n U (fun _ : Unit => phaseValueCoordinates c) :=
      UniformFrechetBounds.affine (norm_nonneg _) (fun _ : Unit =>
        BoundedContinuousFunction.const Space3 ((fun i j => kr i j), 0, 0))
        (fun _ => le_rfl) (phaseValueCoordinatesLinear c)
    have hRate (i : RateIndex) : UniformFrechetBounds n U (fun (_ : Unit) p => D i p) := by
      simpa only [zero_add] using
        (UniformFrechetBounds.affine (n := n) (r := R) (A := 0) le_rfl
          (fun _ : Unit => (0 : RealL2)) (fun _ => norm_zero.le) (D i))
    have hTerm (i j : RateIndex) : UniformFrechetBounds n U (fun _ : Unit => T i j) := by
      have hCoeff := (hValues.boundedComposition hU (hG i j)).clm hU boundedFieldToLpTop
      have hProd := hCoeff.bilinear (hRate i) hU (mult.holderL volume ∞ 2 2)
      exact hProd.bilinear (hRate j) hU (mult.lpPairing volume 2 2)
    exact UniformFrechetBounds.sum Finset.univ
      (fun i _ => UniformFrechetBounds.sum Finset.univ (fun j _ => hTerm i j) hU) hU
  · intro y p hy hreg hfin hdet
    let z : FieldInput := (coordinates 2 y,p)
    let a := realizeAux p
    let f (i : RateIndex) (x : Space3) := (baseDensityRates c y a x).entry i
    let I (i j : RateIndex) (x : Space3) := C i j z x * f i x * f j x
    have hD (i : RateIndex) : ⇑(D i z) =ᵐ[volume] f i := fieldRate_ae c hy p i
    have hC (i j : RateIndex) (x : Space3) : C i j z x = rateEntry c (baseDensityValues c y a x) i j := by
      have h := hGref i j ((fieldValues c z x).coords) (hdet x).1 (hdet x).2
      have hcoords (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
      simpa only [C, boundedComposition_apply, phaseValueCoordinates_apply, hcoords,
        z, a, fieldValues_eq_baseDensityValues c hy] using h
    have hI (i j : RateIndex) : Integrable (I i j) :=
      integrable_bounded_coefficient ((Lp.memLp (D i z)).ae_eq (hD i))
        ((Lp.memLp (D j z)).ae_eq (hD j)) (C i j z).continuous (C i j z).norm_coe_le_norm
    have he (i j : RateIndex) : T i j z = ∫ x, I i j x := by
      dsimp only [T]
      rw [mult.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [mult.coeFn_holder (r := 2) (L i j z) (D i z),
        (C i j z).memLp_top.coeFn_toLp, hD i, hD j] with x h₁ h₂ h₃ h₄
      simp only [ContinuousLinearMap.holderL_apply_apply,h₁,mult,ContinuousLinearMap.mul_apply',L,h₂,h₃,h₄,I]
    change (∑ i, ∑ j, T i j z) = Energy.action c y 0 a
    rw [Energy.action_eq_first hreg hfin]
    calc
      _ = ∫ x, ∑ i, ∑ j, I i j x := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hI i j)]
        exact Finset.sum_congr rfl fun j _ => he i j
      _ = _ := by
        apply integral_congr_ae
        exact .of_forall fun x => by
          change (∑ i, ∑ j, I i j x) = Hamiltonian.firstDensity c (Energy.data y)
            (Energy.potentials a) (Energy.multipliers a) x + Energy.source c y 0 a x
          rw [Energy.source_off c y 0 a x rfl, add_zero, firstDensity_eq_ratePair, densityRatePair_expand]
          simp only [I,hC,f,baseDensityValues,baseDensityRates]

/-- The canonical integral on the completed variables is smooth to each finite order. -/
theorem phaseAction_smooth_on_det_range (c : Constants) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (n : ℕ) : ∃ F : FieldInput → ℝ, ContDiff ℝ n F ∧
      ∀ (y : Amp) (p : Auxiliary 2), SmoothEnergy y →
        Energy.RegularPoint c y (realizeAux p) → Energy.finite c y 0 (realizeAux p) →
        (∀ x, m ≤ (fieldValues c (coordinates 2 y,p) x).metric.det ∧
          (fieldValues c (coordinates 2 y,p) x).metric.det ≤ M) →
        F (coordinates 2 y,p) = Energy.action c y 0 (realizeAux p) := by
  obtain ⟨F, hF, _, hAction⟩ := phaseAction_uniform_on_det_range c hm hM n
  exact ⟨F, hF, hAction⟩

/-- The frozen physical action has a common derivative price on a bounded
ball and a positive determinant band. Its free direction may have both
scalar and transverse traceless components. -/
theorem phaseAction_frozen_slope_le (c : Constants) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (R : ℝ) : ∃ C ≥ (0 : ℝ), ∀ {y w : Amp}, SmoothEnergy y → SmoothEnergy w →
      ∀ (p : Auxiliary 2), ‖((coordinates 2 y, p) : FieldInput)‖ < R →
      (∀ᶠ τ : ℝ in 𝓝 0,
        Energy.RegularPoint c (y + τ • w) (realizeAux p) ∧ ∀ x : Space3,
        let D := (baseDensityValues c (y + τ • w) (realizeAux p) x).metric.det
        m ≤ D ∧ D ≤ M) →
      ∃ d : ℝ, HasDerivAt (fun τ : ℝ => Energy.action c (y + τ • w) 0 (realizeAux p)) d 0 ∧
        |d| ≤ C * xNorm 2 w := by
  obtain ⟨F, hF, hBounds, hAction⟩ := phaseAction_uniform_on_det_range c hm hM 1
  obtain ⟨C, hC, hBound⟩ := (hBounds R).bounds
  refine ⟨C, hC, ?_⟩
  intro y w hy hw p hp hRegular
  let q : FieldInput := (coordinates 2 y, p)
  let v : FieldInput := (coordinates 2 w, 0)
  have hq : q ∈ Metric.ball (0 : FieldInput) R := by
    simpa only [Metric.mem_ball, dist_zero_right, q] using hp
  have hF' := hBound () q hq 1 le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hq, norm_iteratedFDeriv_one] at hF'
  let P (τ : ℝ) := q + τ • v
  have hP : HasDerivAt P v 0 := by
    simpa only [P, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have hD : HasDerivAt (fun τ : ℝ => F (P τ)) (fderiv ℝ F q v) 0 :=
    (hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP (by simp [P])
  refine ⟨fderiv ℝ F q v, hD.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hRegular] with τ ⟨hReg, hDet⟩
    let Y := y + τ • w
    have hY : SmoothEnergy Y := fun n => x_add (hy n) (x_smul τ (hw n))
    have hCoord : P τ = (coordinates 2 Y, p) := by
      simp only [P, q, v, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Y,
        coordinates_add (hy 2) (x_smul τ (hw 2)), coordinates_smul τ (hw 2)]
    have hField (x : Space3) :
        phaseValueCoordinates c (P τ) x = (baseDensityValues c Y (realizeAux p) x).coords := by
      rw [phaseValueCoordinates_apply, hCoord, fieldValues_eq_baseDensityValues c hY]
    have hFin : Energy.finite c Y 0 (realizeAux p) := by
      apply zeroSource_finite_of_bounded_values c Y (realizeAux p)
        (R := ‖phaseValueCoordinates c (P τ)‖) hm
      · simpa only [← hField] using (phaseValueCoordinates c (P τ)).continuous
      · intro x
        rw [← hField]
        exact (phaseValueCoordinates c (P τ)).norm_coe_le_norm x
      · exact fun x => (hDet x).1
      · intro j
        exact (Lp.memLp _).ae_eq (fieldRate_ae c hY p j)
    rw [hCoord]
    exact (hAction Y p hY hReg hFin fun x => by
      rw [fieldValues_eq_baseDensityValues c hY]
      exact hDet x).symm
  · rw [← Real.norm_eq_abs]
    have hv : ‖v‖ ≤ xNorm 2 w := by
      simpa only [v, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using
        coordinates_norm_le_xNorm (hw 2)
    exact ((fderiv ℝ F q).le_opNorm v).trans (mul_le_mul hF' hv (norm_nonneg _) hC)

end QG.Scalar.Geometry.Dirichlet
