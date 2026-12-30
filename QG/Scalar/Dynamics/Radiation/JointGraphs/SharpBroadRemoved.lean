import QG.Scalar.Dynamics.Radiation.Profiles.BroadRemainderPower
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadExtreme
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadFrames

/-! Convergence and comparison of the removed pure cubic series. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {L R D : ℕ → ℝ} {y : ℕ → Amp}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

/-- The removed parts have strong limits on both frames. Their difference
after transporting back to the same frame consists of the extreme-radius insertions. -/
theorem BroadInputs.eitherRemoved (Y : NewtonRows Z visible Ec δ a) (masked : Bool)
    (P : BroadPureExtension cube Z.window) {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ j b,
        let S := completedSectors.scaling (L n)
        let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
        let T := broadRemainder Y P (L n^32) j b
        ∃ z w : completedHilbert.E,
          Tendsto (fun k => Y.A masked b k j (U (v n).1) - T masked k (U (v n).1)) atTop (𝓝 z) ∧
          Tendsto (fun k => Y.A false b k j (S (v n).1) - T false k (S (v n).1)) atTop (𝓝 w) ∧
          ‖z-U (S.symm w)‖ ≤ L n^(-3 : ℝ)*D n := by
  filter_upwards [hL.eventually_ge_atTop 1, hy.smooth,
    BroadInputs.extreme cube Z.window (v := v) hL hy hw h] with n hl label extreme
  intro hN j b S U T
  obtain ⟨⟨zs, hzs⟩, ⟨zu, hzu⟩⟩ := broad_frames c hl label.2 hN
  choose B hB using fun i => broad_low_row cube Z.window i hl label.1 label.2
  let uS := newtonCubicScaled c hl (v n)
  have hTranslation (i : ℕ) :
      ∃ hu : U (v n).1 ∈ (idealColourEnergyPower completedSectors c).domain,
        newtonCubicShell cube Z.window i ⟨U (v n).1, hu⟩ =
          U (S.symm (newtonCubicShell cube Z.window i uS) + (B i (v n)).1) := by
    obtain ⟨G, Q, hG, hEq⟩ := hB i
    rw [hEq]
    exact hG.translate (broad_cubic_soft c hl label.1 label.2) (v n)
  let uU : (idealColourEnergyPower completedSectors c).domain :=
    ⟨U (v n).1, (hTranslation 0).choose⟩
  obtain ⟨hSumU, hLimU⟩ := broad_removed_limit Y P (L n^32) j b uU hzu
  obtain ⟨hSumS, hLimS⟩ := broad_removed_limit Y P (L n^32) j b uS hzs
  let keep := broadExtremeKeep Z.window.d b j (L n^32)
  let f (i : ℕ) := if keep i then newtonCubicShell cube Z.window i uU else 0
  let a (i : ℕ) := if keep i then newtonCubicShell cube Z.window i uS else 0
  let g (i : ℕ) := S.symm (a i)
  let q (i : ℕ) := if keep i then (B i (v n)).1 else 0
  have hTerm (i : ℕ) : f i = U (g i + q i) := by
    by_cases hi : keep i
    · obtain ⟨hu, hEq⟩ := hTranslation i
      simpa only [f, g, a, q, ite_eq_left hi] using hEq
    · simp only [f, g, a, q, ite_eq_right hi, map_zero, add_zero]
  let pull := S.symm.toLinearIsometry.toContinuousLinearMap
  have hASum : Summable a := hSumS
  have hGSum : Summable g := pull.summable hASum
  have hPull : (∑' i, g i) = S.symm (∑' i, a i) := (pull.hasSum hASum.hasSum).tsum_eq
  obtain ⟨_, hTotal⟩ := broad_series_add f g q U hSumU hGSum hTerm
  refine ⟨∑' i, f i, ∑' i, a i, hLimU masked, hLimS false, ?_⟩
  rw [hTotal, ← hPull, map_add, add_sub_cancel_left, U.norm_map]
  exact extreme hl label.2 keep (fun i hi => hi.2) B (fun i _ => hB i)

theorem BroadInputs.removed (Y : NewtonRows Z visible Ec δ a)
    (P : BroadPureExtension cube Z.window) {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ j b,
        let S := completedSectors.scaling (L n)
        let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
        let T := broadRemainder Y P (L n^32) j b
        ∃ z w : completedHilbert.E,
          Tendsto (fun k => Y.A true b k j (U (v n).1) - T true k (U (v n).1)) atTop (𝓝 z) ∧
          Tendsto (fun k => Y.A false b k j (S (v n).1) - T false k (S (v n).1)) atTop (𝓝 w) ∧
          ‖z-U (S.symm w)‖ ≤ L n^(-3 : ℝ)*D n :=
  BroadInputs.eitherRemoved Y true P hL hy hw h

end QG.Scalar.Dynamics.Radiation
