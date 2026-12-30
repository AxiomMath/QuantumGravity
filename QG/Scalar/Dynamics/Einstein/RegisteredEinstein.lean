import QG.Scalar.Dynamics.Einstein.ApertureDynamics
import QG.Scalar.Laboratory.CalibrationData
import QG.Scalar.Laboratory.NewtonEscapeSensor

/-! Volume II, Theorem 3. The two probes and both plan sequences
are chosen after the field, the radial trial and the solved slab. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson QG.Scalar.Integration QG.Scalar.Laboratory Scattering
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe)
open QG.Scalar.Geometry (CalibrationFit)
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The three dynamics conclusions on one registered field. Use the
two momentum probes of the radiation and scattering applications. -/
theorem theorems_three_to_five (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent)
      (f : Factors x), ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧
      Canonical.EinsteinLimit w e S ∧ Canonical.Radiation w e ∧
      Canonical.RadialAssignment.Selected w f ∧ Canonical.Scattering w f := by
  obtain ⟨_,_,_,_,S,_,_,_,_,_,_,_,_,_,_,_,_,_,install⟩ := exists_einstein_dynamics c one_pos
  obtain ⟨D,applyAt⟩ := install one_pos one_pos one_pos
  have hσ : 0 < 4*c.hbar := mul_pos (by norm_num) c.quantum
  obtain ⟨_,_,_,F,_,_,_,atCut⟩ := applyAt (Real.sqrt_pos.mpr hσ) (Real.sq_sqrt hσ.le).symm.le
  let plans := registeredPlans F Nat.succ (fun j => j+2)
  let pulse (v : Test) : Probe := fun _ => ⟨momentumPulse v, momentum_shift_zero v⟩
  let ps : CalibrationFit → List Probe := fun _ => [pulse calibrationInner,pulse calibrationOuter]
  let op := operating S F ps (fun _ _ _ => False)
  obtain ⟨⟨_,scalar,assigned,bounds,_,_,selected,scattering,_⟩,motion,radiation⟩ :=
    atCut Nat.succ (fun j => j+2) ps (fun _ _ _ => False)
  exact ⟨D.final F plans.1 (op .final), D.field F plans.1 (op .final),
    D.background F plans.1 (op .final), D.S, D.factors F plans.1 (op .final),
    scalar,assigned,bounds,motion,radiation,selected,scattering⟩

/-- Volume II, Theorem 3 at arbitrary positive G and ℏ. -/
theorem theorem3 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent),
      Canonical.EinsteinLimit w e S := by
  obtain ⟨x,w,e,S,_,_,_,_,motion,_⟩ := theorems_three_to_five c
  exact ⟨x,w,e,S,motion⟩

end QG.Scalar.Dynamics.Einstein
