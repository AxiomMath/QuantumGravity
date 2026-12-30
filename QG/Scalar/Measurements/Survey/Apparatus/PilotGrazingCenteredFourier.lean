import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingOddSphere
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularCoefficients

/-! The centered scalar angular powers commute with the Fourier map. The same spectral
difference applies on every nonzero momentum sphere. -/

noncomputable section

open scoped ContDiff SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null
open private schwartzAngular schwartzAngular_apply from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingTensorFourier
open private angular_dilate from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingOddSphere

set_option autoImplicit false

local notation "Schwartz" => 𝓢(Space3, ℂ)

def grazingSchwartzCentered (center : ℝ) (f : Schwartz) : Schwartz :=
  -(∑ i : Axis, schwartzAngular i (schwartzAngular i f)) - (center : ℂ) • f

theorem grazingSchwartzCentered_coe (center : ℝ) (f : Schwartz) :
    (grazingSchwartzCentered center f : Space3 → ℂ) = grazingAngularCentered center f := by
  funext k
  have hc (i : Axis) : (schwartzAngular i f : Space3 → ℂ) = grazingAngular i f :=
    funext (schwartzAngular_apply i f)
  simp only [grazingSchwartzCentered, sub_apply, neg_apply, sum_apply, smul_apply,
    smul_eq_mul, grazingAngularCentered, schwartzAngular_apply, hc]

theorem grazingSchwartzCentered_iterate_coe (center : ℝ) (m : ℕ) (f : Schwartz) :
    ((grazingSchwartzCentered center)^[m] f : Space3 → ℂ) =
      (grazingAngularCentered center)^[m] (f : Space3 → ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      grazingSchwartzCentered_coe, ih]

theorem grazingComplexFourier_centered (center : ℝ) (f : Schwartz) :
    grazingComplexFourier (grazingSchwartzCentered center f) =
      grazingSchwartzCentered center (grazingComplexFourier f) := by
  simp only [grazingSchwartzCentered, map_sub, map_neg, map_sum, grazingComplexFourier_angular,
    map_smul]

theorem grazingComplexFourier_centered_iterate (center : ℝ) (m : ℕ) (f : Schwartz) :
    grazingComplexFourier ((grazingSchwartzCentered center)^[m] f) =
      (grazingSchwartzCentered center)^[m] (grazingComplexFourier f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      grazingComplexFourier_centered, ih]

private theorem grazingAngularCentered_dilate {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (center r : ℝ) :
    grazingAngularCentered center (fun x => f (r • x)) =
      fun x => grazingAngularCentered center f (r • x) := by
  funext x
  unfold grazingAngularCentered
  simp_rw [angular_dilate hf r, angular_dilate (grazingAngular_smooth hf _) r]

private theorem grazingAngularCentered_iterate_dilate {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (center r : ℝ) (m : ℕ) :
    (grazingAngularCentered center)^[m] (fun x => f (r • x)) =
      fun x => ((grazingAngularCentered center)^[m] f) (r • x) := by
  have hSmooth (q : ℕ) : ContDiff ℝ ∞ ((grazingAngularCentered center)^[q] f) := by
    induction q with
    | zero => exact hf
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      exact grazingAngularCentered_smooth ih _
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, grazingAngularCentered_dilate (hSmooth m)]
    simp only [Function.iterate_succ_apply']

theorem grazingScalarAngularCoefficient_fourier_centered (H : Harmonics) (l : ℕ)
    (j : Fin (2*l+1)) (center r : ℝ) (m : ℕ) (f : Schwartz) :
    grazingScalarAngularCoefficient H l j
        (fun x => grazingComplexFourier ((grazingSchwartzCentered center)^[m] f) (r • x)) =
      ((((l : ℝ) * (l+1) - center : ℝ) : ℂ))^m *
        grazingScalarAngularCoefficient H l j (fun x => grazingComplexFourier f (r • x)) := by
  have hf : ContDiff ℝ ∞ (fun x => grazingComplexFourier f (r • x)) :=
    ((grazingComplexFourier f).smooth ⊤).comp (contDiff_id.const_smul r)
  rw [grazingComplexFourier_centered_iterate]
  change grazingScalarAngularCoefficient H l j
    (fun x => ((grazingSchwartzCentered center)^[m] (grazingComplexFourier f) : Space3 → ℂ) (r • x)) = _
  rw [grazingSchwartzCentered_iterate_coe, ← grazingAngularCentered_iterate_dilate
    ((grazingComplexFourier f).smooth ⊤), grazingScalarAngularCoefficient_centered_iterate H l j center m hf]

end QG.Scalar.Laboratory.NativePilotAdmission
