import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcEntry
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcExtra
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFrequencySplit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitJointDefect
import QG.Scalar.Dynamics.Einstein.Rotations.RotationArc

/-! `sp:II:dy:profiles`. The signed physical rotation at a bounded moving centre. A small
frequency square also permits the local unmasked generator on the same classical arc. -/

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
    {L : ℕ → ℝ} {j : ℕ → ℕ} {x : ℕ → Amp} {z : Bool} {t : ℝ} {f : ℕ → ℝ → Amp}

theorem OrbitArc.rotation
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hj : Tendsto j atTop atTop)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (hx : BroadEntry c L (fun _ => 1) x) (h : OrbitArc C Z.window δ a j z L x f)
    (ht : |t| ≤ 1) (masked : Bool)
    (hFlat : masked = false → ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) →
      BroadFrequencyBound W L (fun n => f n (q n))) :
    RotationCut c L (broadFrameLabel c L x) (broadFrameLabel c L (fun n => f n t))
      (fun n => (broadRawGroup Y masked z (if masked then j n else 0)).flow ((-1/c.hbar)*t)) := by
  obtain ⟨g,α,hc⟩ := h.centre hδ ha ht
  have hIn := orbit_bounded_input hx
  have hD := h.extra hIn hL ht
  obtain ⟨H,hSize⟩ := h.bounds hIn ht
  let G n := broadRawGroup Y masked z (if masked then j n else 0)
  have hDefect : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) →
      BroadJointDefect C Z.window δ a j z L (fun n => toEnergy c (f n (q n)))
        (fun n => (G n).generator) := by
    intro q hq
    have hEntry := h.entry Z.scheduled hL hx (q := q) (fun n =>
      uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-1) 1) (abs_le.mp ht) (hq n))
    obtain ⟨_,hLabels,hIntervals⟩ := orbit_entry_labels W hL hEntry
    have hValid := hc.mono fun _ hn s hs => And.intro (hn.symbol s hs).1 (hn.regular s)
    have hPrices := broad_prices Z.scheduled hL hPay hValid hD hq
    have hLow := hD.low hL hq
    cases masked
    · have hFreq := hFlat rfl q hq
      have hy := orbit_frequency_labels hFreq hL hEntry
      obtain ⟨B,hB,hF⟩ := hFreq
      have hSmall := hEntry.frequencyFlat (broad_frequency_small hL hB hF)
      exact broad_flat_defect Y hL hj hδ ha hy hIntervals hPrices hLow hSmall hm
        (broadRawGroup Y false z 0)
    · exact orbit_joint_defect Y hL hj hδ ha hLabels hIntervals hPrices hLow
        (fun n => broadRawGroup Y true z (j n))
  have hCut := rotation_arc Z.scheduled hPay hL hj hm hδ ha hc hD hSize
    (fun n => (G n).stone) hDefect
  simp only [broadLabel,h.start] at hCut
  exact hCut

end QG.Scalar.Dynamics.Einstein
