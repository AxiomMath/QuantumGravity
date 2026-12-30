import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseSecondDifference
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseJointCore
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseStepsRapid

/-! Signed strength differences for either orientation of the
quadratic comparison, on arbitrary normalized incident columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_add bound_enlarge bound_smul bound_sum)

variable {c : Constants} {N : ℕ} {W : Windows}

set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert


open private broad_counted_core from QG.Scalar.Dynamics.Radiation.Profiles.BroadLeading

variable {s : ResponseScale} {t : ℝ} {k : ℕ}

/-- Price of one derivative multiplied by the finite step. -/
def responseStepPrice (s : ResponseScale) (k : ℕ) (n : ℕ) : ℝ :=
  ((s.L n)^k)⁻¹ * s.R n

theorem ResponseDynamics.steps (U V W : ResponseDynamics Ec Jc t)
    (hV : ResponseInsertion Ec Jc s t (responseStepPrice s k) (V.gen - U.gen))
    (hW : ResponseInsertion Ec Jc s t (responseStepPrice s k) (W.gen - U.gen))
    (hSum : ResponseInsertion Ec Jc s t (responseStepPrice s k * responseStepPrice s k)
      ((V.gen - U.gen) + (W.gen - U.gen)))
    {r q : ℝ} (hr : r ∈ uIcc 0 t) (hq : q ∈ uIcc 0 t)
    {v : ℕ → completedHilbert.E} (hv : ScaleColumn Ec s 1 v) :
    ResponseSteps s k (fun n => U.flow n r q (v n)) (fun n => V.flow n r q (v n))
      (fun n => W.flow n r q (v n)) := by
  let rr := fun _ : ℕ => r
  let qq := fun _ : ℕ => q
  have hE := (completedSectors.energyScale c.quantum).nonnegative
  obtain ⟨w,hw,hCount,hDiff⟩ := ScaleColumn.joint (c := c) hv
  let u : ℕ → CoreJ := fun n => ⟨(w n).1,broad_counted_core (w n) (hCount n)⟩
  let y := fun (T : ResponseDynamics Ec Jc t) n => (T.orbit rr u n q).1
  have hApprox (T : ResponseDynamics Ec Jc t) (p : ℝ) (hp : 0 < p) :
      ∀ᶠ n in atTop, ‖T.flow n r q (v n) - y T n‖ ≤ s.L n^(-p) := by
    filter_upwards [T.solution rr u,hDiff p hp] with n hT hd
    dsimp only [y]
    rw [(hT.2 q).1]
    change ‖T.flow n r q (v n) - T.flow n r q (u n).1‖ ≤ _
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact hd
  refine ResponseSteps.of_rapid (u := y U) (v := y V) (w := y W) ?_
    (hApprox U) (hApprox V) (hApprox W)
  intro ε hε
  have hA := U.difference V hE hV (r := rr) (q := qq) (v := u)
    (fun _ => hr) (fun _ => hq) hw
  have hB := U.difference W hE hW (r := rr) (q := qq) (v := u)
    (fun _ => hr) (fun _ => hq) hw
  have hC := U.second_difference V W hE hV hW hSum (r := rr) (q := qq) (v := u)
    (fun _ => hr) (fun _ => hq) hw
  rw [mul_one] at hA hB
  filter_upwards [hA.norm hε,hB.norm hε,hC.norm hε] with n h₁ h₂ h₃
  refine ⟨h₁,h₂,?_⟩
  simpa only [y, qq, Submodule.coe_sub, Submodule.coe_add, Pi.mul_apply,
    responseStepPrice, pow_two] using h₃

end QG.Scalar.Dynamics.Einstein
