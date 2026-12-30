import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcEntry
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcExtra
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Einstein.Transport.OrbitJointDefect
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcVariation
import QG.Scalar.Dynamics.Radiation.Profiles.BroadQuadraticForms
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadJointPath

/-! Joint-column tracking at each moving date of a masked unit-strength arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

local notation "Auto" => Unitary completedHilbert completedHilbert

/-- A single joint column follows the masked physical evolution at the chosen
partial dates to every inverse-power order. -/
theorem orbit_joint_paths {c : Constants} {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp}
    {N j₀ visible : ℕ} {η Ec δ a : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W} {j : ℕ → ℕ}
    (Y : NewtonRows Z visible Ec δ a) {i : Bool} {f : ℕ → ℝ → Amp}
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hj : Tendsto j atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    (hf : OrbitArc C Z.window δ a j i L x f) :
    let y := fun n t => toEnergy c (f n t)
    let G := fun n => broadRawGroup Y true i (j n)
    ∀ {v}, JointColumn (completedSectors.jointEnergy c.hbar 1) L v →
      ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc 0 1) →
      let A (n : ℕ) (q : ℝ) : Auto := pulseLabFrame (base c) completedSectors (L n)
        (broadLabel c (L n) (y n) q)
      ∃ u, JointColumn (completedSectors.jointEnergy c.hbar 1) L u ∧
        ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
          ‖(G n).flow ((-1/c.hbar)*s n) (A n 0 (v n)) - A n (s n) (u n)‖ ≤ (L n)^(-p) := by
  intro y G
  have ht : |(1 : ℝ)| ≤ 1 := by norm_num
  obtain ⟨g, α, hc⟩ := hf.centre hδ ha ht
  have hExtra := hf.extra (orbit_bounded_input hx) hL ht
  have hValid := hc.mono fun _ hn s hs => And.intro (hn.symbol s hs).1 (hn.regular s)
  have hDefect : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 1) →
      BroadJointDefect C Z.window δ a j i L (fun n => y n (q n))
        (fun n => (G n).generator) := by
    intro q hq
    have hEntry := hf.entry Z.scheduled hL hx (q := q) (fun n =>
      uIcc_subset_Icc (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (abs_le.mp ht) (hq n))
    obtain ⟨_, hLabels, hIntervals⟩ := orbit_entry_labels W hL hEntry
    exact orbit_joint_defect Y hL hj hδ ha hLabels hIntervals
      (broad_prices Z.scheduled hL hPay hValid hExtra hq) (hExtra.low hL hq) G
  obtain ⟨A, hA, hForms⟩ := broad_quadratic_forms Z.scheduled hPay hL hδ ha hc hExtra
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨U, hU⟩ := broad_joint_evolution hJ hL (-1/c.hbar) A (hA.mono fun _ hn => hn.1)
    (hForms _ (.inl rfl))
  choose! θ hθ using fun n (h : BroadColourCentre C Z.window δ a (j n) i (L n) 1
    (y n) (g n) (α n)) => h.phase
  have hPhase := hc.mono hθ
  have hVariation := broad_arc_variation hL hc hPhase (hA.mono fun _ hn => hn.2) hU
    (fun n => (G n).stone) hDefect
  intro v hv s hs
  exact broad_joint_path hL (hPhase.mono fun _ hn => hn.1) hVariation hv s hs

end QG.Scalar.Dynamics.Einstein
