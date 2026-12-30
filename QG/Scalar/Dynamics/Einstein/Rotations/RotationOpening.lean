import QG.Scalar.Dynamics.Einstein.Rotations.RotationArc
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlatMotion

/-! The two physical realizations of one colour. In the flat case the
unmasked local Stone group uses exactly the retained profile trajectory. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {η E₀ δ a : ℝ} {Z : Choice c C 25 η j₀ W} (Y : NewtonRows Z visible E₀ δ a)
    {L b : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp}

theorem rotation_opening
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hj : Tendsto j atTop atTop)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hx : BroadEntry c L b x) (h : OpeningArc C Z.window δ a j z L x f)
    (ht : |t| ≤ 1) (masked : Bool)
    (hFlat : masked = false → BroadFlatArc c W L t (fun n s => toEnergy c (f n s))) :
    RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L (fun n => f n t))
      (fun n => (broadRawGroup Y masked z (if masked then j n else 0)).flow ((-1/c.hbar)*t)) := by
  have hb' : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  obtain ⟨H,_,hH⟩ := hx.amplitude hb
  obtain ⟨g,α,hc⟩ := h.centre hδ ha ht
  have hy := h.labels Z.scheduled hL hx.intervals hx.input hb' ht
  have hD := h.extra hx.input hL hb' ht
  have hi : ∀ᶠ n in atTop, normAmp (toAmp c (toEnergy c (f n 0))) ≤ H := by
    simpa only [h.start] using hH
  have hPath := broad_tangent_path Z.scheduled hPay hL hj hm hδ ha hy hc hi 1 zero_lt_one
  obtain ⟨B,_,hB⟩ := hy.uniformBound 2
  have hSize : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      xNorm 2 (toEnergy c (f n s)) ≤ max B (H+1) ∧
      normAmp (toAmp c (toEnergy c (f n s))) ≤ max B (H+1) := by
    filter_upwards [hB,hPath] with n hn hp s hs
    exact ⟨(hn s hs).trans (le_max_left ..),(hp s hs).1.trans (le_max_right ..)⟩
  have hDefect : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) →
      BroadJointDefect C Z.window δ a j z L (fun n => toEnergy c (f n (q n)))
        (fun n => (broadRawGroup Y masked z (if masked then j n else 0)).generator) := by
    intro q hq
    cases masked
    · obtain ⟨hLabels,hIntervals,_⟩ := hy id tendsto_id q hq
      have hValid := hc.mono fun _ hn s hs => And.intro (hn.symbol s hs).1 (hn.regular s)
      exact broad_flat_defect Y hL hj hδ ha hLabels hIntervals
        (broad_prices Z.scheduled hL hPay hValid hD hq) (hD.low hL hq)
        (hFlat rfl id tendsto_id q hq) hm (broadRawGroup Y false z 0)
    · exact broad_arc_defect Y hPay hL hj hδ ha hy hc hD
        (fun n => broadRawGroup Y true z (j n)) q hq
  have hCut := rotation_arc Z.scheduled hPay hL hj hm hδ ha hc hD hSize
    (fun n => (broadRawGroup Y masked z (if masked then j n else 0)).stone) hDefect
  simp only [broadLabel,h.start] at hCut
  exact hCut

end QG.Scalar.Dynamics.Einstein
