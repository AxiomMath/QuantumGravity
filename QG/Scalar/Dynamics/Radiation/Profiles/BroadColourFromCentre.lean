import QG.Scalar.Dynamics.Radiation.Profiles.BroadQuadraticForms
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointEvolution

/-! The signed leading comparison and the pure quadratic motion use one
retained symbol and one joint realization on the original fitted path. -/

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

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)

variable {j₀ visible : ℕ} {η E₀ δ a t : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {L : ℕ → ℝ} {j : ℕ → ℕ} {b : Bool}
    {y g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ}

/-- For either sign of the duration, construct both propagators before
choosing the incident radius, vector, graph order or approximation rate. -/
theorem broad_colour_of_centre
    (Y : NewtonRows Z visible E₀ δ a) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) {B : ℝ}
    (hB : 0 < B) (hu : ∀ᶠ n in atTop, d n ≤ B * L n)
    (hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n)
    (hδ : 0 < δ) (ha : 0 < a) (hy : BroadColourLabels c W L t y)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C Z.window δ a (j n) b (L n) t
      (y n) (g n) (α n))
    (hD : BroadExtra c L t y) (G : ∀ n, BroadRawGroup Y true b (j n)) :
    BroadTransfer (base c) completedSectors L (fun n => broadLabel c (L n) (y n) 0)
      (fun n => broadLabel c (L n) (y n) t)
      (fun n => (G n).flow ((-1/c.hbar)*t)) ∧
    ∃ (A : ℕ → ℝ → EndJ) (V : ℕ → ℝ → ℝ → Unitary completedHilbert completedHilbert),
      (∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, BroadQuadraticLift C Z.window δ a (j n) b (L n)
        (y n s) (g n s) (α n s) (A n s)) ∧ BroadJointFlow Jc L t (-1/c.hbar) A V := by
  obtain ⟨A,hA,hForms⟩ := broad_quadratic_forms Z.scheduled hPay hL hδ ha hc hD
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨V,hV⟩ := broad_joint_evolution hJ hL (-1/c.hbar) A (hA.mono fun _ h => h.1)
    (hForms _ (.inl rfl))
  exact ⟨broad_colour_of_quadratic Y hF hL hd hB hu hm hδ ha hy hc A hA
    (hForms _ (.inr rfl)) G,A,V,hA.mono fun _ h => h.2,hV⟩

end QG.Scalar.Dynamics.Radiation
