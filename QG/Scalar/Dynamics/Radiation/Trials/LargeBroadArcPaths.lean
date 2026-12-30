import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadJointPath

/-! Leading transport and joint-column tracking on one reached opening arc. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows legEnergy)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

variable {N j₀ visible : ℕ} {η Ec δ a : ℝ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {Z : Choice c C 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {d : ℕ → ℝ} {j : ℕ → ℕ} {sign : Bool}

/-- On the reached arc, one quadratic Hamiltonian supplies the leading
transport and the joint-column correction at every selected partial date. -/
theorem broad_arc_paths (Y : NewtonRows Z visible Ec δ a) {i : Bool} {f : ℕ → ℝ → Amp}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hj : Tendsto j atTop atTop) (hx : BroadEntry c L b x)
    (hf : OpeningArc C Z.window δ a j i L x f) :
    let y := fun n t => toEnergy c (f n t)
    let G := fun n => broadRawGroup Y true i (j n)
    BroadColourLabels c W L 1 y ∧
      ∃ (g : ℕ → ℝ → Amp) (α θ : ℕ → ℝ → ℝ) (V : ℕ → ℝ → Auto),
        BroadColourTransport c L 1 V ∧
        (∀ᶠ n in atTop, BroadColourCentre C Z.window δ a (j n) i (L n) 1 (y n) (g n) (α n) ∧
          BroadColourPhase c (L n) 1 (y n) (g n) (α n) (θ n) ∧
          BroadLeadingColour C Z.window δ a (j n) i (L n) 1 (F i) (y n) (g n) (α n) (V n)) ∧
        ∀ {v}, JointColumn (completedSectors.jointEnergy c.hbar 1) L v →
          ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc 0 1) →
          let A (n : ℕ) (q : ℝ) : Auto := pulseLabFrame (base c) completedSectors (L n)
            (broadLabel c (L n) (y n) q)
          ∃ u, JointColumn (completedSectors.jointEnergy c.hbar 1) L u ∧
            ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
              ‖(G n).flow ((-1/c.hbar)*s n) (A n 0 (v n)) - A n (s n) (u n)‖ ≤ (L n)^(-p) := by
  intro y G
  have hb' : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  have ht : |(1 : ℝ)| ≤ 1 := by norm_num
  have hLabels := hf.labels Z.scheduled hL hx.intervals hx.input hb' ht
  have hExtra := hf.extra hx.input hL hb' ht
  obtain ⟨g, α, hc⟩ := hf.centre hδ ha ht
  obtain ⟨A, hA, hForms⟩ := broad_quadratic_forms Z.scheduled hPay hL hδ ha hc hExtra
  obtain ⟨V, hTransport, hLead⟩ := broad_leading_transport hF hL A hA (hForms _ (.inr rfl))
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨U, hU⟩ := broad_joint_evolution hJ hL (-1/c.hbar) A (hA.mono fun _ hn => hn.1)
    (hForms _ (.inl rfl))
  choose! θ hθ using fun n (h : BroadColourCentre C Z.window δ a (j n) i (L n) 1
    (y n) (g n) (α n)) => h.phase
  have hPhase := hc.mono hθ
  have hVariation := broad_arc_variation hL hc hPhase (hA.mono fun _ hn => hn.2) hU
    (fun n => (G n).stone) (broad_arc_defect Y hPay hL hj hδ ha hLabels hc hExtra G)
  refine ⟨hLabels, g, α, θ, V, hTransport, hc.and (hPhase.and hLead), ?_⟩
  intro v hv s hs
  exact broad_joint_path hL (hPhase.mono fun _ hn => hn.1) hVariation hv s hs

end QG.Scalar.Dynamics.Radiation
