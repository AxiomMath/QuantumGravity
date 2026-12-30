import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointGenerator
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcVacuum
import QG.Scalar.Dynamics.Radiation.Trials.BroadHistory

/-! The true signed colour, on the leading ball and on the moving vacuum. -/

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

/-- At every selection of dates the fitted centre gives the true
generator equation up to the controlled joint correction. -/
theorem broad_arc_defect (Y : NewtonRows Z visible E₀ δ a)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (hδ : 0 < δ) (ha : 0 < a) (hy : BroadColourLabels c W L t u)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C Z.window δ a (j n) b (L n) t
      (u n) (g n) (α n))
    (hD : BroadExtra c L t u) (G : ∀ n, BroadRawGroup Y true b (j n))
    (q : ℕ → ℝ) (hq : ∀ n, q n ∈ uIcc 0 t) :
    BroadJointDefect C Z.window δ a j b L (fun n => u n (q n)) (fun n => (G n).generator) := by
  obtain ⟨hLabels,hIntervals,_⟩ := hy id tendsto_id q hq
  have hValid := hc.mono fun _ hn s hs => And.intro (hn.symbol s hs).1 (hn.regular s)
  exact broad_joint_defect Y hL hj hδ ha hLabels hIntervals
    (broad_prices Z.scheduled hL hPay hValid hD hq) (hD.low hL hq) G

/-- The leading comparison and the corrected vacuum comparison of an
actual signed colour, with the tangent tested at its joint quadratic flow. -/
theorem broad_colour_of_tangent
    (Y : NewtonRows Z visible E₀ δ a) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) {B : ℝ}
    (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B * L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hδ : 0 < δ) (ha : 0 < a) (hy : BroadColourLabels c W L t u)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C Z.window δ a (j n) b (L n) t
      (u n) (g n) (α n))
    (hD : BroadExtra c L t u) (G : ∀ n, BroadRawGroup Y true b (j n))
    (hT : ∀ (A : ℕ → ℝ → EndJ) (V : ℕ → ℝ → ℝ → Unitary completedHilbert completedHilbert),
      (∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, BroadQuadraticLift C Z.window δ a (j n) b (L n)
        (u n s) (g n s) (α n s) (A n s)) → BroadJointFlow Jc L t (-1/c.hbar) A V →
        FittedTangentAt completedSectors (fun n => V n 0 t) atTop) :
    BroadMotion (base c) completedSectors L (fun n => broadLabel c (L n) (u n) 0)
      (fun n => broadLabel c (L n) (u n) t) (fun n => (G n).flow ((-1/c.hbar)*t)) := by
  obtain ⟨hLead,A,V,hA,hV⟩ := broad_colour_of_centre Y hF hPay hL hd hB hu hm hδ ha hy hc hD G
  have hj := (broad_meeting_radii hL hd hB hu hm).1
  exact ⟨hLead,broad_arc_vacuum hL hc hA hV (fun n => (G n).stone)
    (broad_arc_defect Y hPay hL hj hδ ha hy hc hD G) (hT A V hA hV)⟩

end QG.Scalar.Dynamics.Radiation
