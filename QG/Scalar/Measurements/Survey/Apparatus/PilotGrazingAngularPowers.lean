import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularRescaled

/-! Iterated centered angular derivatives on the actual scalar
carrier and its fixed-size chart. -/

noncomputable section
open scoped ContDiff

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel
open private grazingAngularChartOperator_const_mul from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularRescaled

set_option autoImplicit false
set_option maxHeartbeats 1800000

@[fun_prop] theorem grazingAngularScaledResidual_smooth {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (z v q : Space3) (δ ε t : ℝ) :
    ContDiff ℝ ∞ (grazingAngularScaledResidual z v q δ ε t f) := by
  have hCross (i : Axis) : ContDiff ℝ ∞ (fun x => (grazingCross x q i : ℂ)) := by
    simp only [grazingCross_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact ContDiff.sum fun j _ => (grazingCrossCoefficient_smooth i j).mul contDiff_const
  unfold grazingAngularScaledResidual
  push_cast
  apply ContDiff.sum
  intro i _
  have hD := grazingAngularChartOperator_smooth hf z (δ * ε^4) i
  have ha := grazingAngularScaledPhase_smooth v q δ ε i
  have hDa := grazingAngularChartOperator_smooth (ha.mul hf) z (δ * ε^4) i
  have hDD := grazingAngularChartOperator_smooth hD z (δ * ε^4) i
  fun_prop

private theorem grazingAngularScaledResidual_const_mul
    (z v q : Space3) (δ ε t : ℝ) (a : ℂ) {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (y : Space3) :
    grazingAngularScaledResidual z v q δ ε t (fun x => a * f x) y =
      a * grazingAngularScaledResidual z v q δ ε t f y := by
  unfold grazingAngularScaledResidual
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hpart : (fun x => grazingAngularScaledPhase v q δ ε i x * (a * f x)) =
      (fun x => a * (grazingAngularScaledPhase v q δ ε i x * f x)) :=
    funext fun x => by ring
  have hfirst :
      grazingAngularChartOperator z (δ * ε^4) i (fun x => a * f x) =
        (fun x => a * grazingAngularChartOperator z (δ * ε^4) i f x) :=
    funext fun x => grazingAngularChartOperator_const_mul z (δ * ε^4) i a hf x
  dsimp only
  rw [hpart, hfirst]
  rw [grazingAngularChartOperator_const_mul _ _ _ _
      ((grazingAngularScaledPhase_smooth v q δ ε i).mul hf),
    grazingAngularChartOperator_const_mul _ _ _ _ (grazingAngularChartOperator_smooth hf _ _ _)]
  ring

def grazingAngularCenteredDemodulated (ξ : Space3) (center : ℝ)
    (f : Space3 → ℂ) (y : Space3) : ℂ :=
  -(∑ i : Axis, grazingAngularConjugate ξ i (grazingAngularConjugate ξ i f) y) -
    (center : ℂ) * f y

@[fun_prop] theorem grazingAngularCenteredDemodulated_smooth {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (ξ : Space3) (center : ℝ) :
    ContDiff ℝ ∞ (grazingAngularCenteredDemodulated ξ center f) :=
  (ContDiff.sum fun i _ => grazingAngularConjugate_smooth
    (grazingAngularConjugate_smooth hf ξ i) ξ i).neg.sub (contDiff_const.mul hf)

private theorem grazingAngularCentered_demodulation {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (ξ : Space3) (center : ℝ) :
    grazingAngularCentered center (fun x => grazingCarrierPhase ξ x * f x) =
      fun x => grazingCarrierPhase ξ x * grazingAngularCenteredDemodulated ξ center f x := by
  funext x
  unfold grazingAngularCentered grazingAngularCenteredDemodulated
  simp_rw [grazingAngular_mul_phase hf ξ,
    grazingAngular_mul_phase (grazingAngularConjugate_smooth hf ξ _) ξ, ← Finset.mul_sum]
  ring

private theorem grazingAngularCentered_iteration {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (ξ : Space3) (center : ℝ) (m : ℕ) :
    (grazingAngularCentered center)^[m] (fun x => grazingCarrierPhase ξ x * f x) =
      fun x => grazingCarrierPhase ξ x * (grazingAngularCenteredDemodulated ξ center)^[m] f x := by
  have hSmooth (k : ℕ) :
      ContDiff ℝ ∞ ((grazingAngularCenteredDemodulated ξ center)^[k] f) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact grazingAngularCenteredDemodulated_smooth ih ξ center
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, grazingAngularCentered_demodulation (hSmooth m)]
    simp only [Function.iterate_succ_apply']

/-- Any number of centered physical angular squares on either signed
scalar carrier gains the same explicit chart factor at each step. -/
theorem grazingAngularCentered_iterate_grazingChart {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (z v q : Space3) {δ ε κ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hκ : 0 < κ)
    (center : ∀ i, grazingCross z q i = ε^2 * v i)
    (m : ℕ) (y : Space3) :
    let d := δ * ε^4
    let K := κ * (ε^9)⁻¹
    let ξ := K • q
    let centerValue := (K * ε^2)^2 * ‖v‖^2
    (grazingAngularCentered centerValue)^[m] (fun x => grazingCarrierPhase ξ x * f x) (z + d • y) =
      grazingCarrierPhase ξ (z + d • y) * ((K^2 * ε^6 : ℝ) : ℂ)^m *
        (grazingAngularScaledResidual z v q δ ε (κ * δ)⁻¹)^[m] (fun x => f (z + d • x)) y := by
  intro d K ξ centerValue
  let R := grazingAngularScaledResidual z v q δ ε (κ * δ)⁻¹
  let D := grazingAngularCenteredDemodulated ξ centerValue
  let τ := ((K^2 * ε^6 : ℝ) : ℂ)
  let b := fun x => f (z + d • x)
  have hb : ContDiff ℝ ∞ b := hf.comp (contDiff_const.add (contDiff_id.const_smul d))
  have hDs (k : ℕ) : ContDiff ℝ ∞ (D^[k] f) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact grazingAngularCenteredDemodulated_smooth ih _ _
  have hRs (k : ℕ) : ContDiff ℝ ∞ (R^[k] b) := by
    induction k with
    | zero => exact hb
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact grazingAngularScaledResidual_smooth ih _ _ _ _ _ _
  have hStep (g : Space3 → ℂ) (hg : ContDiff ℝ ∞ g) (u : Space3) :
      D g (z + d • u) = τ * R (fun x => g (z + d • x)) u := by
    have hi := grazingAngularCentered_grazingChart hg z v q hδ hε hκ center u
    change grazingAngularCentered centerValue (fun x => grazingCarrierPhase ξ x * g x) (z + d • u) =
      grazingCarrierPhase ξ (z + d • u) * τ * R (fun x => g (z + d • x)) u at hi
    rw [grazingAngularCentered_demodulation hg, mul_assoc] at hi
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hi
  have hIter (k : ℕ) (u : Space3) :
      D^[k] f (z + d • u) = τ^k * R^[k] b u := by
    induction k generalizing u with
    | zero => simp [b]
    | succ k ih =>
      rw [Function.iterate_succ_apply', hStep _ (hDs k)]
      rw [funext ih]
      have hr := grazingAngularScaledResidual_const_mul z v q δ ε (κ * δ)⁻¹
        (τ^k) (hRs k) u
      change R (fun x => τ^k * R^[k] b x) u = τ^k * R (R^[k] b) u at hr
      rw [hr, Function.iterate_succ_apply', pow_succ']
      ring
  rw [grazingAngularCentered_iteration hf, mul_assoc]
  exact congrArg (fun t => grazingCarrierPhase ξ (z + d • y) * t) (hIter m y)

end QG.Scalar.Laboratory.NativePilotAdmission
