import QG.Scalar.Dynamics.Radiation.Trials.BroadArcDefect
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentSmall
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFittedTangent

/-! The signed comparison with its actual transported tangent and entrance amplitude. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

variable {t : ℝ} {b : Bool} {u g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

/-- Both comparisons on the same fitted colour with bounded incoming
amplitude. The inverse tangent limit is the identity. -/
theorem broad_colour_motion
    (Y : NewtonRows Z visible E₀ δ a) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) {B : ℝ}
    (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B * L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hδ : 0 < δ) (ha : 0 < a) (hy : BroadColourLabels c W L t u)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C Z.window δ a (j n) b (L n) t
      (u n) (g n) (α n))
    (hD : BroadExtra c L t u) (G : ∀ n, BroadRawGroup Y true b (j n))
    {H : ℝ} (hi : ∀ᶠ n in atTop, normAmp (toAmp c (u n 0)) ≤ H) :
    BroadMotion (base c) completedSectors L (fun n => broadLabel c (L n) (u n) 0)
      (fun n => broadLabel c (L n) (u n) t) (fun n => (G n).flow ((-1/c.hbar)*t)) ∧
    (∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, normAmp (toAmp c (u n s)) ≤ H+1) ∧
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      normAmp (toAmp c (u n s) - toAmp c (u n 0)) ≤ ε := by
  obtain ⟨hj,hR⟩ := broad_meeting_radii hL hd hB hu hm
  have h := broad_tangent_path Z.scheduled hPay hL hj (hR.mono fun _ h => h.1) hδ ha hy hc hi
  refine ⟨broad_colour_of_tangent Y hF hPay hL hd hB hu hm hδ ha hy hc hD G ?_,
    (h 1 one_pos).mono (fun _ h s hs => (h s hs).1),
    fun ε hε => (h ε hε).mono (fun _ h s hs => (h s hs).2.1)⟩
  exact broad_fitted_tangent hδ ha hc
    (fun ε hε => (h ε hε).mono (fun _ h s hs => (h s hs).2.2))

end QG.Scalar.Dynamics.Radiation
