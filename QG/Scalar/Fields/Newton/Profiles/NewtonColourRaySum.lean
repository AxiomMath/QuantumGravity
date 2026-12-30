import QG.Scalar.Laboratory.Newton.Localizers.NewtonRaySum
import QG.Scalar.Fields.Newton.Profiles.NewtonColourLocalMiddle

/-! Evaluation of the norm sum on the local energy and occupation cuts. -/

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The unmasked local row has the literal physical ray sum on every
nonnegative energy window and finite input count. -/
theorem newton_colour_ray_sum {c : Constants} {N q j₀ : ℕ} {ε : ℝ}
    {W : Canonical.RadialDelay.Windows} {cube : WickVertexCubeFamily N}
    (Z : Choice c cube q ε j₀ W) {U : ℝ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U)
    (H : Bool → ℕ → ℕ → Op completedHilbert)
    (hA : ∀ᶠ j in atTop, ∀ i : Bool,
      NewtonColourAt Z.window U (fun _ => 1) (newtonRawKeep Z.window.d i j)
        (fun n => H i n j)) :
    QG.Scalar.Laboratory.NewtonRaySum Z H := by
  unfold QG.Scalar.Laboratory.NewtonRaySum
  filter_upwards [hA] with j hj
  intro i
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
  refine ⟨U d, hU d hd, ?_⟩
  intro Q m v hv hQv
  let P : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
  let x : completedHilbert.E := v
  change Q v = v at hQv
  change P x = x at hv
  have hEval := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum
    ((hj i).identity_sum hd m)
  change HasSum (fun n => (if newtonRawKeep Z.window.d i j n then
    Z.window.datedShell completedSectors (U d) n * P else 0) v)
    (Q (H i m j (Q v))) at hEval
  rw [hQv] at hEval
  refine hEval.congr_fun fun n => ?_
  have hKeep : newtonRawKeep Z.window.d i j n ↔
      Nat.sqrt (Z.window.d + n) % 2 = (if i then 1 else 0) ∧
        r j ^ (2/3 : ℝ) ≤ (2 : ℝ) ^ (Z.window.d + n) := by
    cases i <;> rfl
  by_cases hn : newtonRawKeep Z.window.d i j n
  · rw [ite_eq_left (hKeep.mp hn), ite_eq_left hn]
    change Z.window.datedShell completedSectors (U d) n x =
      (Z.window.datedShell completedSectors (U d) n * P) x
    rw [mul_apply_eq_comp, hv]
  · rw [ite_eq_right (fun hk => hn (hKeep.mpr hk)), ite_eq_right hn]
    change (0 : completedHilbert.E) = (0 : Op completedHilbert) x
    rfl

end QG.Scalar.Fields
