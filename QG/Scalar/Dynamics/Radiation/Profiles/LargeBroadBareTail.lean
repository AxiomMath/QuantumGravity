import QG.Scalar.Fields.Newton.Profiles.NewtonProfileTailSum
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows

/-! The unmasked colour series at a finite count and its retained energy compression. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

/-- The retained unmasked shell sum is self-adjoint and supported on
the chosen energy cap, with an operator-norm tail at finite input count. -/
theorem broad_bare_tail :
    ∀ᶠ l : ℝ in atTop, ∀ (j : ℕ) (b : Bool), ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ l^32) ∧
      ∀ {D : ℝ}, 0 ≤ D →
        let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
        let S := ∑ i ∈ I, Z.window.datedShell completedSectors (Y.U D) i
        let n := ⌈l^4⌉₊
        let M : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
        IsSelfAdjoint S ∧ Q * S * Q = S ∧
          ‖Q * Y.A false b n j * Q - S * M‖ ≤ (l^8)⁻¹ := by
  classical
  filter_upwards [newton_profile_tail_sum cube c (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2] with l hTail
  intro j b
  obtain ⟨I, hI, hTrim⟩ := hTail Z.window Y.windows (B := fun _ => 1)
    (fun _ => NewtonColourMask.one c) (newtonRawKeep Z.window.d b j)
  refine ⟨I, hI, ?_⟩
  intro D hD Q S n M
  refine ⟨?_, ?_, ?_⟩
  · apply isSelfAdjoint_sum
    intro i _
    apply wickVertexDyadic_projectedShell_selfAdjoint
    change star (Y.U D i + star (Y.U D i)) = Y.U D i + star (Y.U D i)
    rw [star_add, star_star, add_comm]
  · dsimp only [S]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Y.windows.project hD i
  · have hWindow : NewtonColourWindowSum Z.window Y.U (fun _ => 1)
        (newtonRawKeep Z.window.d b j) D n (Q * Y.A false b n j * Q) :=
      (Y.unmasked b j).window D hD n
    have hError := hTrim (D := D) hD (T := Q * Y.A false b n j * Q) hWindow
    dsimp only [S]
    rw [Finset.sum_mul]
    simpa only [one_mul, mul_one] using hError

end QG.Scalar.Dynamics.Radiation
