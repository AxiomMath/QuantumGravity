import QG.Scalar.Integration.Placement.RegisteredClockLaunch
import QG.Scalar.Integration.ClockLines.RegisteredLineUniversalRoom

/-! Diverging energy and count edges for the physical line compression
and the sharp active tails in its installed energy windows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Witness Fields QG.Scalar.Geometry
open Canonical.BH (FittedPath native)
open NativeFractionFit (launchCentres)
open PhysicalEnergyWindow
open NativeCoherentPlane (dirPrice)
open private plane from QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane

set_option autoImplicit false

/-- One choice of subpower energy and count edges leaves two units of
headroom over the launch prices and the physical active mean. On any
window installed at the selected narrow plateau, all three sharp tails,
the narrow leakage and the sandwich error hold on the same outer-scale
tail for every active dyad and both kinds of launch centre. -/
theorem exists_lineHeadroom (c : Constants) {J : ℝ} {a : Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (D : RegisteredClockStarts a A extra) (N : ℕ)
    {V : RegisteredFractionInstallation a (D.schedule N)}
    {P : FittedPath (D.schedule N) a} (L : RegisteredFractionLaunch P V) :
    let s := D.schedule N
    let x := (elementaryInputs c).witness
    ∃ (M : ℕ → ℝ) (narrow wide counts : Plateau),
      (∀ j, 0 ≤ M j) ∧ subpower atTop r (fun j => M j + 2) 0 ∧
      Tendsto narrow.edge atTop atTop ∧ Tendsto wide.edge atTop atTop ∧
      Tendsto counts.edge atTop atTop ∧
      (∀ j, L.M j + 2 ≤ narrow.edge j ∧ M j + 2 ≤ narrow.edge j ∧
        wide.edge j = 2 * narrow.edge j ∧ L.K j + 2 ≤ counts.edge j) ∧
      (∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
        let f := r j • dilate (length c (r j)) (native R j y)
        Amplitude f ∧ additiveCentreMean (activeWeight c s j) f ≤ M j ∧
          R / r j * e₀ y ≤ narrow.edge j - 2 ∧ Amplitude (toAmp units y) ∧
          (R / r j)^2 * normAmp (toAmp units y)^2 ≤ counts.edge j - 2) ∧
      ∀ {g : Guard.Cut x s J} (W : Canonical.BH.Windows g), W.energy = narrow →
        ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
          ∀ {n : ℕ} {d : Fin n → Amp}, (∀ i, Amplitude (d i)) →
          ∀ z : Fin n → ℂ, dirPrice d * ‖z‖ ≤ 1/4 →
          let f := r j • dilate (length c (r j)) (native R j y)
          let E := W.activeEnergy j
          let u := x.F.D (plane f d z) x.F.o
          let T := W.energy.window E j 1
          (∀ cap ∈ ({narrow.edge j, wide.edge j - 2 * activeWeightBound s j,
            2 * wide.edge j - activeWeightBound s j} : Set ℝ),
            ‖E.P (Ioi cap) u‖ ≤ Real.exp (-(r j) / 2)) ∧
          ‖u - T u‖ ≤ Real.exp (-(r j) / 2) ∧
          ∀ K : Op x.H, ‖ev u (T * K * T) - ev u K‖ ≤ 2 * ‖K‖ * Real.exp (-(r j) / 2) := by
  intro s x
  obtain ⟨M, narrow, wide, counts, nonneg, slow, hn, hw, hc, edges, apply⟩ :=
    exists_lineUniversalRoom c D N L.M L.K L.nonneg L.countNonneg L.energy L.count
  refine ⟨M, narrow, wide, counts, nonneg, slow, hn, hw, hc, edges, apply P ?_⟩
  have late := eventually_active_stage_of_eventually
    ((eventually_ge_atTop s.floor).mono fun _ hj _ _ => hj)
  filter_upwards [L.caps, late] with R caps live y hy
  obtain ⟨_, ha, _, atRow⟩ := caps y hy
  exact ⟨ha, fun j hj => atRow j (live j hj) (Or.inl hj)⟩

end QG.Scalar.Integration.RegisteredClockBlocks
