import QG.Scalar.Integration.Calibration.RegisteredCalibrationFactors

/-! Signed energy of the actual recentered pair in the original column coordinates. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Canonical.BH.Calibration
open QG.Scalar.Geometry.PriorGaussian
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private densityColumns densityColumns_norm staticCalibrationMean_eq_pulledGraph_lp
  from QG.Scalar.Integration.Calibration.CalibrationStaticGraph

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {F : Factors x} {w : Field x}
    {J : ℝ} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ}
    {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}

/-- The signed target in comoving units retains the exact finite packet
increment, including its multiplier and all second-order terms. -/
def calibrationChargeTarget (T : Control p w A a n) (R : ℝ) : ℝ :=
  c.hbar * (T.diff.contract T.mass.hessian / 2 + R ^ 2 *
    (T.mass.energy (packet (A.y a) (multiplier T.diff T.mass • T.velocity) (R⁻¹ ^ 2)) -
      T.mass.energy (A.y a)))

/-- An operator column comparison in the original carrier. Both applied
columns have been pulled back through the very same maps as their inputs. -/
def calibrationColumnCharge (T : Control p w A a n) (R : ℝ) (ρ : State x.H)
    (z : lp (fun _ : ℕ => x.H.E) 2) (v : x.H.E) : ℝ :=
  length c R * ((⟪densityColumns ρ, z⟫_ℂ).re - (⟪x.F.o, v⟫_ℂ).re) -
    calibrationChargeTarget T R

/-- The actual loaded Gaussian may be represented by its finite carrier
density, with exactly the same recentering and fresh spectral action. -/
theorem calibrationComovingFittedError_eq_columnCharge (hA : Assigned x F)
    (T : Control p w A a n) (E : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    {R : ℝ} (hR : 0 < R) (s₀ : Amp)
    (ρ : State x.H) (hSame : SameState (calibrationUnloaded T R s₀) ρ)
    (z : lp (fun _ : ℕ => x.H.E) 2) (v : x.H.E)
    (hMoved : calibrationMovedEnergyGraph T E sectors basis R s₀ ρ.vec z)
    (hFresh : let f := R • dilate (length c R) (toAmp units (A.y a))
      let U := (E.W sectors basis f).trans (registeredSpectralProduct F)
      Graph x.F.energy.operator (U x.F.o) (U v)) :
    calibrationComovingFittedError T E sectors basis R s₀ =
      calibrationColumnCharge T R ρ z v := by
  let L := length c R
  let f := calibrationReferenceLabel (c := c) R (A.y a)
  let b := calibrationMoveLabel T R
  let d := dilate L s₀
  let σ := calibrationUnloaded T R s₀
  let U := calibrationReadFrame E sectors basis (f + b) d
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hFrames : SameState (inFrame U σ) (inFrame U ρ) := fun O => by
    rw [pushed U σ O, pushed U ρ O, hSame]
  have hRead : staticCalibrationMean E sectors basis σ (f + b) d =
      staticCalibrationMean E sectors basis ρ (f + b) d := by
    have hLaw := sameLaw x.F.energy hFrames
    unfold staticCalibrationMean
    rw [show staticCalibrationLaw E sectors basis σ (f + b) d =
      staticCalibrationLaw E sectors basis ρ (f + b) d from hLaw]
  have hMovedMean := hRead.trans
    (staticCalibrationMean_eq_pulledGraph_lp E sectors basis ρ (f + b) d z hMoved)
  have hGround := staticCalibrationGround_eq_pulled hA E sectors basis f v hFresh
  change calibrationComovingMean E sectors basis L σ (f + b) d -
    calibrationComovingGround (x := x) E sectors basis L f - calibrationChargeTarget T R =
    L * ((⟪densityColumns ρ, z⟫_ℂ).re - (⟪x.F.o, v⟫_ℂ).re) - calibrationChargeTarget T R
  rw [← hMovedMean, ← hGround, staticCalibrationMean_eq_comoving E sectors basis hL,
    staticCalibrationGround_eq_comoving E sectors basis hL, ← mul_sub, ← mul_assoc,
    mul_inv_cancel₀ hL.ne', one_mul]

private theorem unit_column_error {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : H} (hu : ‖u‖ = 1) (z y : H) (b : ℂ) :
    |(⟪u, z⟫_ℂ).re - (⟪u, y⟫_ℂ).re - b.re| ≤ ‖z - y - b • u‖ := by
  have h : ⟪u, b • u⟫_ℂ = b := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  conv_lhs =>
    rw [← Complex.sub_re, ← inner_sub_right, ← h, ← Complex.sub_re, ← inner_sub_right]
  exact (Complex.abs_re_le_norm _).trans (by
    simpa only [hu, one_mul] using norm_inner_le_norm (𝕜 := ℂ) u (z - y - b • u))

/-- A common scalar error cancels before taking norms. The remaining
two norms carry precisely one physical length, with no change of state. -/
theorem calibrationColumnCharge_sub_le (T : Control p w A a n)
    {R : ℝ} (hR : 0 ≤ R) (ρ : State x.H)
    (z y : lp (fun _ : ℕ => x.H.E) 2) (v u : x.H.E) (b : ℂ) :
    |calibrationColumnCharge T R ρ z v - calibrationColumnCharge T R ρ y u| ≤
      length c R * (‖z - y - b • densityColumns ρ‖ + ‖v - u - b • x.F.o‖) := by
  have hVac : ‖x.F.o‖ = 1 := by
    rw [← x.Q.vacuum]
    exact QG.Cutoffs.vacuumNorm x.D
  have hL : 0 ≤ length c R := mul_nonneg hR (Real.sqrt_nonneg _)
  let Z := (⟪densityColumns ρ, z⟫_ℂ).re - (⟪densityColumns ρ, y⟫_ℂ).re - b.re
  let V := (⟪x.F.o, v⟫_ℂ).re - (⟪x.F.o, u⟫_ℂ).re - b.re
  rw [show calibrationColumnCharge T R ρ z v - calibrationColumnCharge T R ρ y u =
        length c R * (Z - V) by unfold calibrationColumnCharge Z V; ring,
    abs_mul, abs_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left ((abs_sub Z V).trans (add_le_add
    (unit_column_error (densityColumns_norm ρ) z y b) (unit_column_error hVac v u b))) hL

end QG.Scalar.Integration
