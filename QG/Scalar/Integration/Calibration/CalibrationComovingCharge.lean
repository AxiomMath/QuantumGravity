import QG.Scalar.Integration.Calibration.CalibrationFittedExpansion
import QG.Scalar.Integration.Calibration.CalibrationStaticGraph
import QG.Scalar.Geometry.Normalization.PriorGaussianEnergyScaling

/-! Exact signed calibration charge in the physical comoving spectrum. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness QG.Approximation
open Canonical.BH.Calibration Geometry.PriorGaussian
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

variable {c : Constants} {x : Realized c}

/-- Undo the physical dilation after the fitted spectral map. The order
keeps the two original preparations and the assigned charge map fixed. -/
def calibrationComovingMean (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (L : ℝ) (ρ : State x.H) (f s : Amp) : ℝ :=
  ∫ e, e ∂stateLaw (inFrame (x.F.scaling L).symm (calibrationSpectralState E S B ρ f s)) x.F.energy

/-- Fresh charge in the same comoving spectrum as the prepared density. -/
def calibrationComovingGround (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (L : ℝ) (f : Amp) : ℝ :=
  ∫ e, e ∂x.F.energy.law ((x.F.scaling L).symm (x.energyMap (x.J (E.W S B f x.F.o))))

theorem staticCalibrationMean_eq_comoving (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (ρ : State x.H) (f s : Amp) :
    staticCalibrationMean E S B ρ f s = L⁻¹ * calibrationComovingMean E S B L ρ f s := by
  let σ := inFrame (x.F.scaling L).symm (calibrationSpectralState E S B ρ f s)
  have h := fock_state_energy_law_scaling x.F hL σ
  have hLaw : staticCalibrationLaw E S B ρ f s = (stateLaw σ x.F.energy).map (L⁻¹ * ·) := by
    rw [← h]
    unfold staticCalibrationLaw
    congr 1
    funext j
    change _ = x.F.energy.law (x.F.scaling L ((x.F.scaling L).symm _))
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  unfold staticCalibrationMean calibrationComovingMean
  rw [hLaw, integral_map (f := fun e : ℝ => e) (by fun_prop : Measurable (L⁻¹ * · : ℝ → ℝ)).aemeasurable
    continuous_id.aestronglyMeasurable]
  exact integral_const_mul _ _

theorem staticCalibrationGround_eq_comoving (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (f : Amp) :
    staticCalibrationGround (x := x) E S B f =
      L⁻¹ * calibrationComovingGround (x := x) E S B L f := by
  let u := x.energyMap (x.J (E.W S B f x.F.o))
  have h := fock_energy_law_scaling x.F hL ((x.F.scaling L).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  change (∫ e, e ∂x.F.energy.law u) =
    L⁻¹ * (∫ e, e ∂x.F.energy.law ((x.F.scaling L).symm u))
  rw [h, integral_map (f := fun e : ℝ => e) (by fun_prop : Measurable (L⁻¹ * · : ℝ → ℝ)).aemeasurable
    continuous_id.aestronglyMeasurable]
  exact integral_const_mul _ _

private theorem radius_div_physicalLength (c : Constants) {R : ℝ} (hR : 0 < R) :
    R * (length c R)⁻¹ = c.mass / c.hbar := by
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hUnits : c.mass * c.length = c.hbar := by
    change Real.sqrt (c.hbar / c.G) * Real.sqrt (c.G * c.hbar) = c.hbar
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by
        field_simp [c.gravity.ne'], Real.sqrt_sq c.quantum.le]
  change R * (R * c.length)⁻¹ = c.mass / c.hbar
  calc
    _ = c.length⁻¹ := by field_simp [hR.ne', hl.ne']
    _ = c.mass / c.hbar := by
      apply (eq_div_iff c.quantum.ne').2
      rw [← hUnits]
      field_simp [hl.ne']

variable {w : Field x} {J : ℝ} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ}
  {g : ScalarModel.BH.Geometry S δ} {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}

/-- The signed comoving charge difference subtracts the covariance
coefficient and the finite energy increment of the original ADM packet. -/
def calibrationComovingFittedError (T : Control p w A a n)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) (R : ℝ) (s₀ : Amp) : ℝ :=
  let L := length c R
  let f := calibrationReferenceLabel (c := c) R (A.y a)
  let b := calibrationMoveLabel T R
  let d := dilate L s₀
  let ρ := calibrationUnloaded T R s₀
  calibrationComovingMean E sectors basis L ρ (f + b) d -
    calibrationComovingGround (x := x) E sectors basis L f -
    c.hbar * (T.diff.contract T.mass.hessian / 2 + R ^ 2 *
      (T.mass.energy (packet (A.y a) (multiplier T.diff T.mass • T.velocity) ((R⁻¹)^2)) -
        T.mass.energy (A.y a)))

/-- The intermediate reading cancels in the signed sum. The loaded and
fresh readings share the exact comoving conversion factor. -/
theorem calibrationSignedRemainder_eq_comoving (T : Control p w A a n)
    (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis) {R : ℝ} (hR : 0 < R) (s₀ : Amp) :
    calibrationCovarianceRemainder T E sectors basis R s₀ +
      calibrationRelativeDilationError T E sectors basis R s₀ =
      (c.mass / c.hbar) * calibrationComovingFittedError T E sectors basis R s₀ := by
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  unfold calibrationCovarianceRemainder calibrationRelativeDilationError calibrationComovingFittedError
  dsimp only
  rw [staticCalibrationMean_eq_comoving E sectors basis hL,
    staticCalibrationMean_eq_comoving E sectors basis hL,
    staticCalibrationGround_eq_comoving E sectors basis hL]
  let G := calibrationComovingGround (x := x) E sectors basis (length c R)
    (calibrationReferenceLabel (c := c) R (A.y a))
  let C := calibrationComovingMean E sectors basis (length c R) (calibrationUnloaded T R s₀)
    (calibrationReferenceLabel (c := c) R (A.y a)) (dilate (length c R) s₀)
  let M := calibrationComovingMean E sectors basis (length c R) (calibrationUnloaded T R s₀)
    (calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R) (dilate (length c R) s₀)
  let H := T.diff.contract T.mass.hessian / 2
  let D := R ^ 2 * (T.mass.energy (packet (A.y a) (multiplier T.diff T.mass • T.velocity) ((R⁻¹)^2)) -
    T.mass.energy (A.y a))
  let l := (length c R)⁻¹
  change R * (l * C - l * G) - c.mass * H + (R * (l * M - l * C) - c.mass * D) =
    (c.mass / c.hbar) * (M - G - c.hbar * (H + D))
  calc
    _ = (R * l) * (M - G) - c.mass * (H + D) := by ring
    _ = _ := by
      rw [radius_div_physicalLength c hR, mul_sub _ (M - G), ← mul_assoc,
        div_mul_cancel₀ _ c.quantum.ne']

end QG.Scalar.Integration
