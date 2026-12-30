import QG.Scalar.Scattering.Collision.Generators.FastTrialWindow
import QG.Scalar.Scattering.RegisteredHard

/-! Stationary nonlinear error on the installed hard trials. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical

open private trialWaveSupport trialWaveSupport_at trialWaveSupport_off trialWaveSupport_compact
  inject_waveSupported scaleLogBound from QG.Scalar.Scattering.Collision.Generators.FullHardStationary
open private installedCollision_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
open private FullCollisionCoreBounds.comparisonCollision_eq from QG.Scalar.Scattering.RegisteredHard

/-- On separated hard trials, the installed stationary collision differs
from its constant and generator terms by the hard loop order. -/
theorem late_stationary {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hrsv : OrdinaryBandReserve p A) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ b : ℕ, ∀ {P : Set (Shell r)} {Q : Set (Shell s)}, Hard P Q →
      ∀ {F : Set (Sector r)} {G : Set (Sector s)}, SmoothPackets c F P → SmoothPackets c G Q →
        ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G, ∀ y,
          Graph x.K.operator (p.trial a u) y →
            ‖⟪p.trial a v, collision x 1 (p.trial a u)⟫_ℂ -
              ⟪p.trial a v, p.trial a u⟫_ℂ - Complex.I * ⟪p.trial a v, y⟫_ℂ‖ ≤
              C * a ^ (r + s) * (1 + |Real.log a|) ^ b := by
  obtain ⟨L, hL, b, hprice⟩ := core.exists_fullCollision_hard_nonlinear_price hrsv hr hs
  refine ⟨b, fun {P} {Q} hard {F} {G} hF hG => ?_⟩
  obtain ⟨D, hD, M, hM, hwindow⟩ := fastTrial_window p hard hF hG
  let H := D ^ (r + s) * (1 + |Real.log D|) ^ b
  let C := L * H * M ^ 2
  refine ⟨C, by dsimp only [C, H]; positivity, ?_⟩
  filter_upwards [eventually_nhdsGT_zero_mul_left hD hprice, self_mem_nhdsWithin]
    with a hband ha u hu v hv y hy
  have ha' : 0 < a := ha
  rw [mul_comm D a] at hband
  let P' := (fun k : Shell r => a • k) '' P
  let Q' := (fun k : Shell s => a • k) '' Q
  have hHard' : Hard P' Q' := hard_dilate hard ha'
  have hu' := supported_rescale (hF.1 u hu).1 ha'
  have hv' := supported_rescale (hG.1 v hv).1 ha'
  have hou := ordered_rescale c a ha' u (hF.1 u hu).2.1
  have hov := ordered_rescale c a ha' v (hG.1 v hv).2.1
  obtain ⟨huE, _, huNorm, hvNorm⟩ := hwindow a ha' u hu v hv
  have huN : finiteCount x r (p.trial a u) := inject_finiteCount p hou
  let u₀ : collisionCoreSubmodule x := ⟨p.trial a u, ⟨r, a * D, huE, huN⟩⟩
  have hraw := hband (hard_permutedShellSet hHard')
    (trialWaveSupport_compact (c := c) hHard'.1) (fun _ hn => trialWaveSupport_off c P' hn)
    (fun _ hn => trialWaveSupport_off c Q' hn)
    (fun _ hk => by rwa [trialWaveSupport_at] at hk) (fun _ hk => by rwa [trialWaveSupport_at] at hk)
    u₀ (p.trial a v) (inject_waveSupported p hu' hou) (inject_waveSupported p hv' hov) huE huN
  have hcoreGraph :
      Graph core.fullSignedRealization.K.operator (p.trial a u) (core.fullCoreOperator u₀) := by
    change Graph core.fullSignedSpectrum.operator (u₀ : x.H.E) (core.fullCoreOperator u₀)
    rw [core.fullSignedSpectrum_operator]
    exact graphMem.mpr (LinearPMap.le_graph_of_le core.fullCoreOperator.le_closure
      (core.fullCoreOperator.mem_graph u₀))
  have hy' : Graph core.fullSignedRealization.K.operator (p.trial a u) y := by
    rwa [← installedCollision_operator_eq core g]
  have hyEq := Spectral.graphUnique hy' hcoreGraph
  change ‖⟪p.trial a v, (show x.H.E from collision core.fullSignedRealization 1 (p.trial a u)) -
      p.trial a u⟫_ℂ / Complex.I - ⟪p.trial a v, core.fullCoreOperator u₀⟫_ℂ‖ ≤
    L * ((a * D) ^ (r + s) * (1 + |Real.log (a * D)|) ^ b) *
      ‖p.trial a u‖ * ‖p.trial a v‖ at hraw
  rw [← hyEq, inner_sub_right, FullCollisionCoreBounds.comparisonCollision_eq core g] at hraw
  have hunit (z w : ℂ) : ‖z - Complex.I * w‖ = ‖z / Complex.I - w‖ := by
    have hz : Complex.I * (z / Complex.I - w) = z - Complex.I * w := by
      rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ Complex.I_ne_zero]
    rw [← hz, norm_mul, Complex.norm_I, one_mul]
  rw [hunit]
  let W := a ^ (r + s) * (1 + |Real.log a|) ^ b
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hscale : (a * D) ^ (r + s) * (1 + |Real.log (a * D)|) ^ b ≤ H * W :=
    scaleLogBound hD ha' b (r + s)
  calc
    _ ≤ L * ((a * D) ^ (r + s) * (1 + |Real.log (a * D)|) ^ b) *
        ‖p.trial a u‖ * ‖p.trial a v‖ := hraw
    _ ≤ L * (H * W) * M * M :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hscale hL) huNorm (norm_nonneg _)
        (by positivity)) hvNorm (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [C, W]; ring

end QG.Scalar.Scattering
