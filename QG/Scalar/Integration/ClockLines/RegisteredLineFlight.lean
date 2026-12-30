import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped

/-! The original signed stopped Fourier line before registration. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (ReleaseIndex)
open QG.Scalar.Binding.RowMate (mateOp)
open private mate_norm from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)
    (K : Hilbert) (s : Schedule) (j : ℕ) (side : Bool)

variable (inputMap : K.E →L[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3))))
    (blockMate : K.E →SL[starRingEnd ℂ] K.E) (stopped : ReleaseIndex → Op x.H)

private abbrev signedInput (v : K.E) : Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3))) :=
  inputMap (if side then v else blockMate v)

/-- Apply the stopped optical fibre, conjugate on the negative side,
and multiply by the original trim at the release age. -/
def lineFlightCoefficients (v : K.E) (e : ReleaseIndex) : x.H.E :=
  let y := stopped e (signedInput x μ K side inputMap blockMate v e)
  QG.Scalar.Binding.OccupiedTrim.w s j e.2.1 • if side then y else mateOp x.θ.boundary.symmetry y

private theorem signedInput_add (v z : K.E) :
    signedInput x μ K side inputMap blockMate (v + z) =
      signedInput x μ K side inputMap blockMate v + signedInput x μ K side inputMap blockMate z := by
  cases side <;> simp [signedInput, map_add]

private theorem signedInput_smul (a : ℂ) (v : K.E) :
    signedInput x μ K side inputMap blockMate (a • v) =
      (if side then a else star a) • signedInput x μ K side inputMap blockMate v := by
  cases side
  · simp only [signedInput, Bool.false_eq_true, ite_false, map_smulₛₗ, starRingEnd_apply, RingHom.id_apply]
  · exact inputMap.map_smul a v

variable (hInput : ‖inputMap‖ ≤ 1) (hMate : ∀ v, ‖blockMate v‖ = ‖v‖)
    (hStopped : ∀ e z, ‖stopped e z‖ ≤ ‖z‖)
    (hmeas : ∀ v, AEStronglyMeasurable (lineFlightCoefficients x μ K s j side inputMap blockMate stopped v)
      (μ.prod (volume : Measure (ℝ × Space3))))

include hStopped in
private theorem coefficients_norm_le (v : K.E) (e : ReleaseIndex) :
    ‖lineFlightCoefficients x μ K s j side inputMap blockMate stopped v e‖ ≤
      QG.Scalar.Binding.OccupiedTrim.w s j e.2.1 * ‖signedInput x μ K side inputMap blockMate v e‖ := by
  let u := signedInput x μ K side inputMap blockMate v e
  let y := stopped e u
  have hsign : ‖if side then y else mateOp x.θ.boundary.symmetry y‖ = ‖y‖ := by
    cases side
    · exact mate_norm (x := x) y
    · rfl
  have hw := QG.Scalar.Binding.OccupiedTrim.w_range s j e.2.1
  change ‖QG.Scalar.Binding.OccupiedTrim.w s j e.2.1 • (if side then y else mateOp x.θ.boundary.symmetry y)‖ ≤
    QG.Scalar.Binding.OccupiedTrim.w s j e.2.1 * ‖u‖
  rw [norm_smul, Real.norm_of_nonneg hw.1, hsign]
  exact mul_le_mul_of_nonneg_left (hStopped e u) hw.1

include hStopped in
private theorem coefficients_norm_le_input (v : K.E) (e : ReleaseIndex) :
    ‖lineFlightCoefficients x μ K s j side inputMap blockMate stopped v e‖ ≤
      ‖signedInput x μ K side inputMap blockMate v e‖ :=
  (coefficients_norm_le x μ K s j side inputMap blockMate stopped hStopped v e).trans
    (mul_le_of_le_one_left (norm_nonneg _) (QG.Scalar.Binding.OccupiedTrim.w_range s j e.2.1).2)

include hStopped hmeas in
private theorem coefficients_memLp (v : K.E) :
    MemLp (lineFlightCoefficients x μ K s j side inputMap blockMate stopped v) 2 (μ.prod (volume : Measure (ℝ × Space3))) :=
  (Lp.memLp (signedInput x μ K side inputMap blockMate v)).of_le (hmeas v)
    (Eventually.of_forall (coefficients_norm_le_input x μ K s j side inputMap blockMate stopped hStopped v))

private def lineFlightValue (v : K.E) : Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3))) :=
  (coefficients_memLp x μ K s j side inputMap blockMate stopped hStopped hmeas v).toLp
    (lineFlightCoefficients x μ K s j side inputMap blockMate stopped v)

private theorem lineFlightValue_ae (v : K.E) :
    lineFlightValue x μ K s j side inputMap blockMate stopped hStopped hmeas v =ᵐ[(μ.prod (volume : Measure (ℝ × Space3)))]
      lineFlightCoefficients x μ K s j side inputMap blockMate stopped v :=
  (coefficients_memLp x μ K s j side inputMap blockMate stopped hStopped hmeas v).coeFn_toLp

private def lineFlightLinear : K.E →ₗ[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3))) where
  toFun := lineFlightValue x μ K s j side inputMap blockMate stopped hStopped hmeas
  map_add' v z := by
    let k := lineFlightValue x μ K s j side inputMap blockMate stopped hStopped hmeas
    let h := lineFlightValue_ae x μ K s j side inputMap blockMate stopped hStopped hmeas
    let C := signedInput x μ K side inputMap blockMate
    have hp := Lp.coeFn_add (C v) (C z)
    rw [← signedInput_add x μ K side inputMap blockMate v z] at hp
    apply Lp.ext
    change k (v + z) =ᵐ[(μ.prod (volume : Measure (ℝ × Space3)))] ⇑(k v + k z)
    filter_upwards [h (v + z), h v, h z, Lp.coeFn_add (k v) (k z), hp]
      with e h₁ h₂ h₃ h₄ hp
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    change signedInput x μ K side inputMap blockMate (v + z) e =
      signedInput x μ K side inputMap blockMate v e + signedInput x μ K side inputMap blockMate z e at hp
    cases side <;>
      simp only [lineFlightCoefficients, hp, Bool.false_eq_true, ite_false, ite_true, map_add, smul_add]
  map_smul' a v := by
    let k := lineFlightValue x μ K s j side inputMap blockMate stopped hStopped hmeas
    let h := lineFlightValue_ae x μ K s j side inputMap blockMate stopped hStopped hmeas
    let C := signedInput x μ K side inputMap blockMate
    have hp := Lp.coeFn_smul (if side then a else star a) (C v)
    rw [← signedInput_smul x μ K side inputMap blockMate a v] at hp
    apply Lp.ext
    change k (a • v) =ᵐ[(μ.prod (volume : Measure (ℝ × Space3)))] ⇑(a • k v)
    filter_upwards [h (a • v), h v, Lp.coeFn_smul a (k v), hp] with e h₁ h₂ h₃ hp
    rw [h₁, h₃, Pi.smul_apply, h₂]
    change signedInput x μ K side inputMap blockMate (a • v) e =
      (if side then a else star a) • signedInput x μ K side inputMap blockMate v e at hp
    cases side <;>
      simp only [lineFlightCoefficients, hp, Bool.false_eq_true, ite_false, ite_true, map_smul,
        map_smulₛₗ, starRingEnd_apply, star_star]
    all_goals exact smul_comm _ _ _

include hInput hMate in
private theorem lineFlightLinear_norm_le (v : K.E) :
    ‖lineFlightLinear x μ K s j side inputMap blockMate stopped hStopped hmeas v‖ ≤ ‖v‖ := by
  have hnorm : ‖lineFlightLinear x μ K s j side inputMap blockMate stopped hStopped hmeas v‖ ≤
      ‖signedInput x μ K side inputMap blockMate v‖ := by
    change ‖(coefficients_memLp x μ K s j side inputMap blockMate stopped hStopped hmeas v).toLp
      (lineFlightCoefficients x μ K s j side inputMap blockMate stopped v)‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    exact eLpNorm_mono_ae (hmeas v)
      (Eventually.of_forall (coefficients_norm_le_input x μ K s j side inputMap blockMate stopped hStopped v))
  refine hnorm.trans ?_
  cases side
  · simpa only [signedInput, Bool.false_eq_true, ite_false, one_mul, hMate v] using
      inputMap.le_of_opNorm_le hInput (blockMate v)
  · simpa only [signedInput, ite_true, one_mul] using inputMap.le_of_opNorm_le hInput v

/-- The literal stopped coefficient defines a contractive complex-linear map. -/
def lineFlightInput : K.E →L[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3))) :=
  (lineFlightLinear x μ K s j side inputMap blockMate stopped hStopped hmeas).mkContinuous 1 fun v => by
    rw [one_mul]
    exact lineFlightLinear_norm_le x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas v

theorem lineFlightInput_ae (v : K.E) :
    lineFlightInput x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas v =ᵐ[(μ.prod (volume : Measure (ℝ × Space3)))]
      fun e =>
        let y := stopped e (inputMap (if side then v else blockMate v) e)
        QG.Scalar.Binding.OccupiedTrim.w s j e.2.1 • if side then y else x.θ.boundary.symmetry.mate y :=
  lineFlightValue_ae x μ K s j side inputMap blockMate stopped hStopped hmeas v

theorem lineFlightInput_pointwise_norm_le (v : K.E) :
    ∀ᵐ e ∂(μ.prod (volume : Measure (ℝ × Space3))),
      ‖lineFlightInput x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas v e‖ ≤
        QG.Scalar.Binding.OccupiedTrim.w s j e.2.1 * ‖inputMap (if side then v else blockMate v) e‖ := by
  filter_upwards [lineFlightInput_ae x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas v]
    with e he
  rw [he]
  exact coefficients_norm_le x μ K s j side inputMap blockMate stopped hStopped v e

theorem lineFlightInput_norm_le (v : K.E) :
    ‖lineFlightInput x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas v‖ ≤ ‖v‖ :=
  lineFlightLinear_norm_le x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas v

/-- Apply the given Fourier isometry to the original stopped line. -/
def lineFlightTransform
    (fourier : Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3))) →ₗᵢ[ℂ]
      Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × ℝ × Space3)))) :
    K.E →L[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × ℝ × Space3))) :=
  fourier.toContinuousLinearMap.comp
    (lineFlightInput x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas)

theorem lineFlightTransform_norm_le
    (fourier : Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3))) →ₗᵢ[ℂ]
      Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × ℝ × Space3)))) (v : K.E) :
    ‖lineFlightTransform x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas fourier v‖ ≤ ‖v‖ := by
  change ‖fourier (lineFlightInput x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas v)‖ ≤ ‖v‖
  rw [LinearIsometry.norm_map]
  exact lineFlightInput_norm_le x μ K s j side inputMap blockMate stopped hInput hMate hStopped hmeas v

end QG.Scalar.Integration.RegisteredClockBlocks
