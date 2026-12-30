import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularPhase

/-! The centered angular operator in the grazing cube chart. Its
normalized coefficients extend smoothly to zero resolution scale. -/

noncomputable section
open scoped ContDiff

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1800000

def grazingAngularChartOperator (z : Space3) (d : ℝ) (i : Axis)
    (f : Space3 → ℂ) (y : Space3) : ℂ :=
  ∑ j : Axis, (Null.crossMatrix (z + d • y) i j : ℂ) * grazingD j f y

@[fun_prop] theorem grazingAngularChartOperator_smooth {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (z : Space3) (d : ℝ) (i : Axis) :
    ContDiff ℝ ∞ (grazingAngularChartOperator z d i f) :=
  ContDiff.sum fun j _ => ((grazingCrossCoefficient_smooth i j).comp
    (contDiff_const.add (contDiff_id.const_smul d))).mul (grazingD_smooth hf j)

private theorem grazingAngularChartOperator_const_mul (z : Space3) (d : ℝ) (i : Axis)
    (c : ℂ) {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (y : Space3) :
    grazingAngularChartOperator z d i (fun x => c * f x) y =
      c * grazingAngularChartOperator z d i f y := by
  simp only [grazingAngularChartOperator, grazingD_mul _ contDiff_const hf,
    grazingD_const, mul_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem grazingAngularChartOperator_add (z : Space3) (d : ℝ) (i : Axis)
    {f g : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : Space3) :
    grazingAngularChartOperator z d i (fun x => f x + g x) y =
      grazingAngularChartOperator z d i f y + grazingAngularChartOperator z d i g y := by
  simp only [grazingAngularChartOperator, grazingD_add _ hf hg, mul_add, Finset.sum_add_distrib]

private theorem grazingCross_affine (z q y : Space3) (d K : ℝ) (i : Axis) :
    grazingCross (z + d • y) (K • q) i =
      K * (grazingCross z q i + d * grazingCross y q i) := by
  fin_cases i <;>
    simp [grazingCross_apply, Null.crossMatrix, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] <;> ring

def grazingAngularScaledPhase (v q : Space3) (δ ε : ℝ) (i : Axis) (y : Space3) : ℂ :=
  Complex.I * ((v i + ε^2 * (δ * grazingCross y q i) : ℝ) : ℂ)

@[fun_prop] theorem grazingAngularScaledPhase_smooth (v q : Space3) (δ ε : ℝ) (i : Axis) :
    ContDiff ℝ ∞ (grazingAngularScaledPhase v q δ ε i) := by
  have h := grazingAngularPhaseCoefficient_smooth q i
  have hCross : ContDiff ℝ ∞ (fun x : Space3 => (grazingCross x q i : ℂ)) := by
    simp only [grazingCross_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact ContDiff.sum fun j _ => (grazingCrossCoefficient_smooth i j).mul contDiff_const
  unfold grazingAngularScaledPhase
  push_cast
  fun_prop

def grazingAngularScaledConjugate (z v q : Space3) (δ ε t : ℝ) (i : Axis)
    (f : Space3 → ℂ) (y : Space3) : ℂ :=
  grazingAngularScaledPhase v q δ ε i y * f y +
    ((ε^3 * t : ℝ) : ℂ) * grazingAngularChartOperator z (δ * ε^4) i f y

@[fun_prop] theorem grazingAngularScaledConjugate_smooth {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (z v q : Space3) (δ ε t : ℝ) (i : Axis) :
    ContDiff ℝ ∞ (grazingAngularScaledConjugate z v q δ ε t i f) :=
  ((grazingAngularScaledPhase_smooth v q δ ε i).mul hf).add
    (contDiff_const.mul (grazingAngularChartOperator_smooth hf z (δ * ε^4) i))

/-- After division by K ε² the rotational derivative of the modulated
envelope has the frozen angular symbol, an ε² variation, and an ε³
derivative on the fixed-size chart. Here ε = N^(-1/4). -/
theorem grazingAngularConjugate_grazingChart {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (z v q : Space3) {δ ε κ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hκ : 0 < κ)
    (center : ∀ i, grazingCross z q i = ε^2 * v i)
    (i : Axis) (y : Space3) :
    let d := δ * ε^4
    let K := κ * (ε^9)⁻¹
    grazingAngularConjugate (K • q) i f (z + d • y) =
      ((K * ε^2 : ℝ) : ℂ) * grazingAngularScaledConjugate z v q δ ε (κ * δ)⁻¹ i
        (fun x => f (z + d • x)) y := by
  dsimp only
  rw [grazingAngularConjugate, grazingAngular_chart hf i z y (by positivity),
    grazingAngularPhaseCoefficient, grazingCross_affine, center i,
    grazingAngularScaledConjugate, grazingAngularScaledPhase]
  rw [grazingAngularChartOperator, Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hδ.ne', Complex.ofReal_ne_zero.mpr hε.ne',
    Complex.ofReal_ne_zero.mpr hκ.ne']
  ring

def grazingAngularScaledResidual (z v q : Space3) (δ ε t : ℝ)
    (f : Space3 → ℂ) (y : Space3) : ℂ :=
  let D := grazingAngularChartOperator z (δ * ε^4)
  let a := grazingAngularScaledPhase v q δ ε
  let b := fun i => δ * grazingCross y q i
  ∑ i : Axis, ((((2 * v i * b i + ε^2 * b i^2 : ℝ) : ℂ)) * f y -
    ((ε * t : ℝ) : ℂ) * (a i y * D i f y + D i (fun x => a i x * f x) y) -
    ((ε^4 * t^2 : ℝ) : ℂ) * D i (D i f) y)

private theorem scaledConjugate_const_mul (z v q : Space3) (δ ε t : ℝ) (i : Axis)
    (a : ℂ) (f : Space3 → ℂ) (hf : ContDiff ℝ ∞ f) (y : Space3) :
    grazingAngularScaledConjugate z v q δ ε t i (fun x => a * f x) y =
      a * grazingAngularScaledConjugate z v q δ ε t i f y := by
  rw [grazingAngularScaledConjugate, grazingAngularChartOperator_const_mul _ _ _ _ hf,
    grazingAngularScaledConjugate]
  ring

private theorem scaledPhase_square (v q : Space3) (δ ε : ℝ) (i : Axis) (y : Space3) :
    -(grazingAngularScaledPhase v q δ ε i y)^2 - (v i : ℂ)^2 =
      (ε : ℂ)^2 * ((2 * v i * (δ * grazingCross y q i) +
        ε^2 * (δ * grazingCross y q i)^2 : ℝ) : ℂ) := by
  rw [grazingAngularScaledPhase, mul_pow, Complex.I_sq, neg_one_mul, neg_neg]
  push_cast
  ring

/-- Subtracting the central squared angular momentum extracts two
powers of the resolution parameter from the centered angular operator. -/
theorem grazingAngularScaledConjugate_centeredSquare (z v q : Space3) (δ ε t : ℝ)
    {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (y : Space3) :
    -(∑ i : Axis, grazingAngularScaledConjugate z v q δ ε t i
      (grazingAngularScaledConjugate z v q δ ε t i f) y) -
      (‖v‖ ^ 2 : ℝ) • f y =
        (ε : ℂ)^2 * grazingAngularScaledResidual z v q δ ε t f y := by
  let P := grazingAngularScaledConjugate z v q δ ε t
  let D := grazingAngularChartOperator z (δ * ε^4)
  let a := grazingAngularScaledPhase v q δ ε
  let b := fun i => δ * grazingCross y q i
  rw [EuclideanSpace.real_norm_sq_eq, Complex.real_smul, Complex.ofReal_sum,
    Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  change (∑ i : Axis, (-P i (P i f) y - ((v i ^ 2 : ℝ) : ℂ) * f y)) =
    (ε : ℂ)^2 * ∑ i : Axis, _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hExpand : P i (P i f) y =
    a i y * (a i y * f y + ((ε^3 * t : ℝ) : ℂ) * D i f y) +
      ((ε^3 * t : ℝ) : ℂ) *
        (D i (fun x => a i x * f x) y + ((ε^3 * t : ℝ) : ℂ) * D i (D i f) y) := by
    dsimp only [P, grazingAngularScaledConjugate, a, D]
    rw [show grazingAngularScaledConjugate z v q δ ε t i f =
      fun x => grazingAngularScaledPhase v q δ ε i x * f x +
        ((ε^3 * t : ℝ) : ℂ) * grazingAngularChartOperator z (δ * ε^4) i f x from rfl,
      grazingAngularChartOperator_add _ _ _
        ((grazingAngularScaledPhase_smooth v q δ ε i).mul hf)
        (contDiff_const.mul (grazingAngularChartOperator_smooth hf z (δ * ε^4) i)),
      grazingAngularChartOperator_const_mul _ _ _ _
        (grazingAngularChartOperator_smooth hf z (δ * ε^4) i)]
  have hSquare := scaledPhase_square v q δ ε i y
  change -(a i y)^2 - (v i : ℂ)^2 =
    (ε : ℂ)^2 * ((2 * v i * b i + ε^2 * b i^2 : ℝ) : ℂ) at hSquare
  rw [hExpand]
  change _ = (ε : ℂ)^2 *
    ((((2 * v i * b i + ε^2 * b i^2 : ℝ) : ℂ)) * f y -
      ((ε * t : ℝ) : ℂ) * (a i y * D i f y + D i (fun x => a i x * f x) y) -
      ((ε^4 * t^2 : ℝ) : ℂ) * D i (D i f) y)
  push_cast at hSquare ⊢
  linear_combination hSquare * f y

/-- The full centered physical rotation square on the signed scalar
packet has the factor K² ε⁶. The angular gap scale is K² ε⁴. -/
theorem grazingAngularCentered_grazingChart {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (z v q : Space3) {δ ε κ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hκ : 0 < κ)
    (center : ∀ i, grazingCross z q i = ε^2 * v i)
    (y : Space3) :
    let d := δ * ε^4
    let K := κ * (ε^9)⁻¹
    let ξ := K • q
    let centerValue := (K * ε^2)^2 * ‖v‖^2
    grazingAngularCentered centerValue (fun x => grazingCarrierPhase ξ x * f x) (z + d • y) =
      grazingCarrierPhase ξ (z + d • y) *
        ((K^2 * ε^6 : ℝ) : ℂ) *
        grazingAngularScaledResidual z v q δ ε (κ * δ)⁻¹ (fun x => f (z + d • x)) y := by
  intro d K ξ centerValue
  let b := fun x => f (z + d • x)
  let A := grazingAngularScaledConjugate z v q δ ε (κ * δ)⁻¹
  let τ := (K * ε^2 : ℝ)
  have hb : ContDiff ℝ ∞ b := hf.comp (contDiff_const.add (contDiff_id.const_smul d))
  have h₁ (i : Axis) (u : Space3) :
      grazingAngularConjugate ξ i f (z + d • u) = (τ : ℂ) * A i b u :=
    grazingAngularConjugate_grazingChart hf z v q hδ hε hκ center i u
  have h₂ (i : Axis) :
      grazingAngularConjugate ξ i (grazingAngularConjugate ξ i f) (z + d • y) =
        (τ : ℂ)^2 * A i (A i b) y := by
    have h := grazingAngularConjugate_grazingChart (grazingAngularConjugate_smooth hf ξ i)
      z v q hδ hε hκ center i y
    change _ = (τ : ℂ) * A i (fun u => grazingAngularConjugate ξ i f (z + d • u)) y at h
    rw [funext (h₁ i)] at h
    rw [h]
    change (τ : ℂ) * grazingAngularScaledConjugate z v q δ ε (κ * δ)⁻¹ i
      (fun u => (τ : ℂ) * A i b u) y = _
    rw [scaledConjugate_const_mul z v q δ ε (κ * δ)⁻¹ i (τ : ℂ) (A i b)
      (grazingAngularScaledConjugate_smooth hb z v q δ ε (κ * δ)⁻¹ i)]
    ring
  unfold grazingAngularCentered
  simp_rw [grazingAngular_mul_phase hf ξ,
    grazingAngular_mul_phase (grazingAngularConjugate_smooth hf ξ _) ξ, h₂]
  have hr := grazingAngularScaledConjugate_centeredSquare z v q δ ε (κ * δ)⁻¹ hb y
  simp only [← Finset.mul_sum, ← mul_assoc, Complex.real_smul] at hr ⊢
  have hcenter : (centerValue : ℂ) = (τ : ℂ)^2 * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [centerValue, τ, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hcenter]
  change -(grazingCarrierPhase ξ (z + d • y) * (τ : ℂ)^2 * (∑ i : Axis, A i (A i b) y)) -
      (τ : ℂ)^2 * ((‖v‖^2 : ℝ) : ℂ) * grazingCarrierPhase ξ (z + d • y) * b y = _
  calc
    _ = grazingCarrierPhase ξ (z + d • y) * (τ : ℂ)^2 *
      (-(∑ i : Axis, A i (A i b) y) - ((‖v‖^2 : ℝ) : ℂ) * b y) := by ring
    _ = _ := by
      rw [hr]
      dsimp only [τ]
      push_cast
      ring

end QG.Scalar.Laboratory.NativePilotAdmission
