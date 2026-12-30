import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyShape
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactLeakage
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar

/-! The physical momentum measures of the original and shaped Cauchy vectors. -/

noncomputable section

open Filter Function MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped Classical ContDiff

namespace QG.Scalar.Laboratory

open private tip_lintegral_sq_norm from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private complexModes tsupport_clm_subset from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyShape
open private enclosurePhase from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier
open private chiralCompactFourier_eq_transform1 from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar

/-- The complex Hilbert space of the entire original angular mode family. -/
abbrev AreaComplexModes := lp (fun _ : ModeIndex => ℂ) 2

local instance : Countable Species :=
  Function.Injective.countable
    (f := fun s : Species => match s with | .scalar => (0 : ℕ) | .odd => 1 | .polar => 2)
    (fun {s t} h => by cases s <;> cases t <;> simp_all)

local instance : Countable ModeIndex := Countable.of_equiv _ modeEquiv

private theorem mode_norm_sq {E : ModeIndex → Type*} [∀ j, NormedAddCommGroup (E j)]
    (u : lp E 2) : ‖u‖^2 = ∑' j, ‖u j‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u

private theorem mode_sq_summable {E : ModeIndex → Type*} [∀ j, NormedAddCommGroup (E j)]
    (u : lp E 2) : Summable (fun j => ‖u j‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)

private theorem screen_law_apply (v : dialScreen) (s : Set ℝ) (hs : MeasurableSet s) :
    areaEnclosureScreenMomentum.law v s =
      ENNReal.ofReal (‖areaEnclosureScreenMomentum.P s v‖^2) := by
  let := areaEnclosureScreenMomentum.finite v
  rw [← areaEnclosureScreenMomentum.mass v s hs, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Exact positive-radial coordinate readback determines the full physical
momentum measure. The sum uses all the original modes and Lebesgue measure. -/
theorem areaEnclosureScreenMomentum_law_of_coordinates (t : ℝ) (v : dialScreen)
    (f : ℝ → AreaComplexModes) (hf : Continuous f)
    (hRead : ∀ j : ModeIndex,
      ((areaEnclosureScreenCoordinates t v j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ)
        =ᵐ[areaRadialMeasure] fun p => (Real.sqrt p.val : ℂ) * f p.val j) :
    areaEnclosureScreenMomentum.law v = areaEnclosureRadialLaw f := by
  ext s hs
  let c : Ioi (0 : ℝ) → ℝ := Subtype.val
  let B := c ⁻¹' s
  let w := areaEnclosureScreenCoordinates t (areaEnclosureScreenMomentum.P s v)
  let g (j : ModeIndex) (p : Ioi (0 : ℝ)) := ENNReal.ofReal (p.val * ‖f p.val j‖^2)
  have hc : Measurable c := measurable_subtype_coe
  have hB : MeasurableSet B := hc hs
  have hMode (j : ModeIndex) : ENNReal.ofReal (‖w j‖^2) = ∫⁻ p in B, g j p ∂areaRadialMeasure := by
    rw [← tip_lintegral_sq_norm, ← lintegral_indicator hB]
    apply lintegral_congr_ae
    filter_upwards [areaEnclosureScreenCoordinates_mask t v s hs j, hRead j] with p hp hq
    change ‖w j p‖ₑ ^ (2 : ℝ) = _
    rw [show w j p = _ from hp]
    by_cases h : p ∈ B
    · rw [indicator_of_mem h, indicator_of_mem h, hq]
      change _ = ENNReal.ofReal (p.val * ‖f p.val j‖^2)
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt p.property.le]
    · rw [indicator_of_notMem h, indicator_of_notMem h, enorm_zero, ENNReal.rpow_two, zero_pow (by decide)]
  have hg (j : ModeIndex) : Measurable (g j) := by
    let L := lp.evalCLM ℂ (fun _ : ModeIndex => ℂ) 2 j
    exact (hc.mul (((L.continuous.comp hf).measurable.comp hc).norm.pow_const 2)).ennreal_ofReal
  have hDensity : Measurable (fun p : ℝ => ENNReal.ofReal (p * ‖f p‖^2)) :=
    (continuous_id.mul (hf.norm.pow 2)).measurable.ennreal_ofReal
  have hTotal (p : Ioi (0 : ℝ)) :
      (∑' j, g j p) = ENNReal.ofReal (p.val * ‖f p.val‖^2) := by
    rw [mode_norm_sq, ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg p.property.le (sq_nonneg _))
        ((mode_sq_summable (f p.val)).mul_left p.val)]
  calc
    _ = ENNReal.ofReal (‖w‖^2) := by
      rw [screen_law_apply v s hs]
      exact congrArg (fun r : ℝ => ENNReal.ofReal (r^2))
        ((areaEnclosureScreenCoordinates t).norm_map _).symm
    _ = ∑' j, ENNReal.ofReal (‖w j‖^2) := by
      rw [mode_norm_sq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (mode_sq_summable w)]
    _ = ∑' j, ∫⁻ p in B, g j p ∂areaRadialMeasure := tsum_congr hMode
    _ = ∫⁻ p in B, (∑' j, g j p) ∂areaRadialMeasure :=
      (lintegral_tsum (fun j => (hg j).aemeasurable)).symm
    _ = ∫⁻ p in B, ENNReal.ofReal (p.val * ‖f p.val‖^2) ∂areaRadialMeasure :=
      lintegral_congr (fun p => hTotal p)
    _ = areaEnclosureRadialLaw f s := by
      rw [areaEnclosureRadialLaw, withDensity_apply _ hs, ← map_comap_subtype_coe measurableSet_Ioi]
      exact (setLIntegral_map hs hDensity hc).symm

private theorem mode_physicalFourier {ℏ a b : ℝ} {q : ℝ → AreaComplexModes} {r : ℝ → ℝ}
    (hq : Integrable q) (hS : support q ⊆ Icc a b)
    (j : ModeIndex) (hReal : ∀ x, q x j = (r x : ℂ)) (p : ℝ) :
    areaEnclosurePhysicalFourier ℏ a b q p j = (Real.sqrt (2/ℏ) : ℂ) * transform1 r p := by
  let L := lp.evalCLM ℂ (fun _ : ModeIndex => ℂ) 2 j
  let K (x : ℝ) := Complex.exp (enclosurePhase x * (p : ℂ))
  have hCont : Continuous K := by unfold K enclosurePhase; fun_prop
  have hAbs (x : ℝ) : ‖K x‖ = 1 := by
    unfold K enclosurePhase
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hI : Integrable (fun x => K x • q x) (volume.restrict (Icc a b)) :=
    hq.integrableOn.norm.mono' (hCont.aestronglyMeasurable.smul hq.integrableOn.aestronglyMeasurable)
      (ae_of_all _ (fun x => by rw [norm_smul, hAbs, one_mul]))
  have hEvalInt :
      L (∫ x in Icc a b, K x • q x) = ∫ x in Icc a b, K x • (r x : ℂ) := by
    refine (L.integral_comp_comm hI).symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    exact (L.map_smul (K x) (q x)).trans (congrArg (K x • ·) (hReal x))
  have hr : Integrable r := by
    have he : (fun x => Complex.reCLM (L (q x))) = r := funext (fun x => by
      change (q x j).re = _
      rw [hReal]
      rfl)
    rw [← he]
    exact Complex.reCLM.integrable_comp (L.integrable_comp hq)
  have hrS : support r ⊆ Icc a b := by
    intro x hx
    apply hS
    intro hxq
    apply hx
    exact Complex.ofReal_eq_zero.mp ((hReal x).symm.trans (by simp [hxq]))
  unfold areaEnclosurePhysicalFourier
  have hEval : L (areaEnclosureCompactFourier a b q p) =
      areaEnclosureCompactFourier a b (fun x => (r x : ℂ)) p := by
    unfold areaEnclosureCompactFourier
    exact (L.restrictScalars ℝ).map_smul _ _ |>.trans
      (congrArg ((Real.sqrt (2 * Real.pi))⁻¹ • ·) hEvalInt)
  change (Real.sqrt (2/ℏ) : ℂ) * L (areaEnclosureCompactFourier a b q p) = _
  rw [hEval, chiralCompactFourier_eq_transform1 hr hrS p]

private theorem mode_physicalFourier_radial {ℏ a b : ℝ} {q : ℝ → AreaComplexModes} {r : ℝ → ℝ}
    (hq : Integrable q) (hS : support q ⊆ Icc a b)
    (j : ModeIndex) (hReal : ∀ x, q x j = (r x : ℂ)) (p : Ioi (0 : ℝ)) :
    (Real.sqrt p.val : ℂ) * areaEnclosurePhysicalFourier ℏ a b q p.val j =
      (Real.sqrt (2*p.val/ℏ) : ℂ) * transform1 r p.val := by
  rw [mode_physicalFourier hq hS j hReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (le_of_lt p.property)]
  congr 3
  ring

/-- Complexification of the full real shaped offset profile in the original
angular coordinates. -/
def areaEnclosureShapeComplexModeFamily (b : ℝ) (z : Label) (s : ℝ) : AreaComplexModes :=
  complexModes (areaEnclosureShapeModeFamily b z s)

theorem areaEnclosureShapeComplexModeFamily_apply {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (s : ℝ) (j : ModeIndex) :
    areaEnclosureShapeComplexModeFamily b z s j =
      (transformShape (areaEnclosureModeCauchyProfile b z) j s : ℂ) := by
  change (areaEnclosureShapeModeFamily b z s j : ℂ) = _
  rw [areaEnclosureShapeModeFamily_apply hab z hQ hP]

theorem areaEnclosureShapeComplexModeFamily_regular {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    ContDiff ℝ ∞ (areaEnclosureShapeComplexModeFamily b z) ∧
      tsupport (areaEnclosureShapeComplexModeFamily b z) ⊆ Icc (b-a) (b+a) := by
  have h := areaEnclosureShapeModeFamily_regular hab z hQ hP
  exact ⟨complexModes.contDiff.comp h.1,
    (tsupport_clm_subset complexModes (areaEnclosureShapeModeFamily b z)).trans h.2⟩

private theorem physicalFourier_real_continuous {ℏ a b : ℝ} {q : ℝ → AreaComplexModes}
    (hq : Integrable q) :
    Continuous (fun p : ℝ => areaEnclosurePhysicalFourier ℏ a b q p) := by
  have h : Continuous (areaEnclosureCompactFourier a b q) :=
    (areaEnclosureCompactFourier_differentiable hq.integrableOn).continuous
  exact (h.const_smul (Real.sqrt (2/ℏ))).comp Complex.continuous_ofReal

/-- The momentum measure of the original Cauchy vector is the exact
radial law of its full compact angular-valued Fourier profile. -/
theorem areaEnclosureCauchyPoint_law {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    areaEnclosureScreenMomentum.law (areaEnclosureCauchyPoint hℏ z) =
      areaEnclosureRadialLaw (fun p =>
        areaEnclosurePhysicalFourier ℏ (b-a) (b+a) (areaEnclosureCauchyModeFamily b z) p) := by
  obtain ⟨hSmooth, hSupp⟩ := areaEnclosureCauchyModeFamily_regular hab z hQ hP
  have hInt : Integrable (areaEnclosureCauchyModeFamily b z) :=
    hSmooth.continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure hSupp)
  apply areaEnclosureScreenMomentum_law_of_coordinates b _ _ (physicalFourier_real_continuous hInt)
  intro j
  refine (areaEnclosureScreenCoordinates_cauchy hab hℏ z hQ hP j).trans (ae_of_all _ fun p => ?_)
  exact (mode_physicalFourier_radial hInt ((subset_tsupport _).trans hSupp) j
    (fun x => areaEnclosureCauchyModeFamily_apply hab z hQ hP x j) p).symm

/-- The momentum measure of the already shaped Cauchy vector is the exact
radial law of the compact Fourier transform of the installed shaped profile. -/
theorem areaEnclosureShapePoint_law {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    areaEnclosureScreenMomentum.law (areaEnclosureShapePoint hab hℏ z hQ hP) =
      areaEnclosureRadialLaw (fun p =>
        areaEnclosurePhysicalFourier ℏ (b-a) (b+a) (areaEnclosureShapeComplexModeFamily b z) p) := by
  obtain ⟨hSmooth, hSupp⟩ := areaEnclosureShapeComplexModeFamily_regular hab z hQ hP
  have hInt : Integrable (areaEnclosureShapeComplexModeFamily b z) :=
    hSmooth.continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure hSupp)
  apply areaEnclosureScreenMomentum_law_of_coordinates b _ _ (physicalFourier_real_continuous hInt)
  intro j
  rw [areaEnclosureShapePoint, LinearIsometryEquiv.apply_symm_apply]
  refine (areaEnclosureShapeCoordinates_apply_ae hab hℏ z hQ hP j).trans (ae_of_all _ fun p => ?_)
  exact (mode_physicalFourier_radial hInt ((subset_tsupport _).trans hSupp) j
    (fun x => areaEnclosureShapeComplexModeFamily_apply hab z hQ hP x j) p).symm

end QG.Scalar.Laboratory
