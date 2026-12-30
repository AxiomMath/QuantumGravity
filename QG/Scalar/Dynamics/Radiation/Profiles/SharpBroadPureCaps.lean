import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadReference
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadSeries
import QG.Scalar.Fields.Newton.Profiles.NewtonColourLocalMiddle
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows

/-! Exact finite energy caps for the pure cubic operators and the unmasked row. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The fixed-count cubic extension equals the reference shell when the
energy cap contains the input and the full transfer width. -/
theorem broad_pure_caps {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) :
    let M (n : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    ∀ V : ℕ → ℕ → Op completedHilbert,
      (∀ n i (v : completedHilbert.E) (h : M n v ∈ (idealColourEnergyPower completedSectors c).domain),
        V n i v = newtonCubicShell C w i ⟨M n v, h⟩) →
      ∀ {D : ℝ} (hD : 0 ≤ D), ∀ {E : ℝ}, 0 ≤ E → E+2*w.C₁ ≤ D →
        ∀ n i v, boundedEnergy (base c) E v → V n i v = broadReference C w hD i (M n v) := by
  intro M V hV D hD E hE hCap n i v hv
  have hInput : boundedEnergy (base c) E (M n v) :=
    (DFunLike.congr_fun (number_energy_commute (base c) n E).eq.symm v).trans (congrArg (M n) hv)
  obtain ⟨y, hy, _⟩ := reached_wait_capped_power (completedSectors.fock c.hbar).energy
    (completedSectors.energyScale c.quantum).nonnegative hE (by norm_num : (0 : ℝ) ≤ 253) hInput
  let u : (idealColourEnergyPower completedSectors c).domain := ⟨M n v, hy.1⟩
  have hWidth : 2*w.C₁/idealColourCutRadius w i ≤ 2*w.C₁ :=
    div_le_self (by linarith [w.energy, c.quantum]) (idealColourCut_radius_one w i)
  have hInterior : E + 2*w.C₁/idealColourCutRadius w i ≤ D := by
    linarith only [hWidth, hCap]
  exact (hV n i v hy.1).trans (broad_reference_interior C w hD i u hInput hInterior).symm

/-- On an energy-capped input the count-cut unmasked row equals its literal
series of dated shells at any ceiling containing the transfer width. -/
theorem broad_unmasked_sum {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a) :
    ∀ {D : ℝ}, 0 ≤ D → ∀ {E : ℝ}, E+2*Z.window.C₁ ≤ D →
      ∀ b j (n : ℕ) v, boundedEnergy (base c) E v →
        HasSum (fun i => if newtonRawKeep Z.window.d b j i then
          Z.window.datedShell completedSectors (Y.U D) i ((base c).F.number.P (Iic (n : ℝ)) v)
          else 0) (Y.A false b n j v) := by
  intro D hD E hCap b j n v hv
  let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
  have hClip : (Q * Y.A false b n j * Q) (P v) = Y.A false b n j v :=
    broad_series_clip Z.window (fun _ => NewtonColourMask.one c) (Y.unmasked b j) n hv hCap
  have hPP : P (P v) = P v := by
    change ((base c).F.number.P (Iic (n : ℝ)) * (base c).F.number.P (Iic (n : ℝ))) v = P v
    rw [← (base c).F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    rfl
  rw [← hClip]
  refine ((ContinuousLinearMap.apply ℂ completedHilbert.E (P v)).hasSum
    ((Y.unmasked b j).identity_sum hD n)).congr_fun fun i => ?_
  by_cases hi : newtonRawKeep Z.window.d b j i
  · simp only [ite_eq_left hi, ContinuousLinearMap.apply_apply]
    change Z.window.datedShell completedSectors (Y.U D) i (P v) =
      Z.window.datedShell completedSectors (Y.U D) i (P (P v))
    rw [hPP]
  · simp only [ite_eq_right hi, ContinuousLinearMap.apply_apply, zero_apply]

end QG.Scalar.Dynamics.Radiation
