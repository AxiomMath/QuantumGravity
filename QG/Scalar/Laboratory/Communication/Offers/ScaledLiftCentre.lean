import QG.Scalar.Laboratory.Communication.Offers.ScaledEntry
import QG.Scalar.Laboratory.Communication.Offers.CircleOpenedCost

/-! The reached packet and its pulled-back opening row conjugate on the
same scaled trajectory. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step)
open ScaledCircle (circle)
open ScaledTrajectory (trajectory trajectory_U)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι} {L ε : ℝ}
  {O : Ordinary A} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)} {r : ℕ}
  (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
  (hL : 0 < L) (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p)
  {C : Circle O 1 ε y g slots}

local notation "J" => S.scaling L
local notation "scaledTraj" => trajectory a S b hx hL hq hp

/-- The physical lift of an opened column is the transported unit-scale
lift, with both dates divided by the physical stage scale. -/
theorem liftPacket_opened_scaling (hF : x.F = S.fock c.hbar) (B : DialBank x r)
    (s : Preset) (P : Trajectory C) (t u : ℝ) (R : Op x.H) (v : x.H.E) :
    liftPacket (ScaledBank.bank S hF hL B) (circle a S b hx hL hq hp C) s u
      (fun θ => (scaledTraj P).U θ u (((scaledTraj P).U θ t).symm (carry J R ((scaledTraj P).U θ t (J v))))) =
    J (circlePostLift P B s (t / L) (u / L) R v) := by
  have hSeed (θ : ℝ) :
      ((scaledTraj P).U θ t).symm (carry J R ((scaledTraj P).U θ t (J v))) =
        J (circleOpenedSeed P (t / L) R v θ) := by
    apply ((scaledTraj P).U θ t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, trajectory_U, carryAt, trajectory_U]
    rw [circleOpenedSeed, LinearIsometryEquiv.apply_symm_apply]
  simp_rw [hSeed, trajectory_U]
  refine ScaledEntry.liftPacket_scaling a S b hx hL hq hp C hF B s u _ ?_
  exact continuousAction (fun θ => P.U θ (u / L))
    (fun z => (P.continuous z).comp (continuous_id.prodMk continuous_const))
    (circleOpenedSeed_continuous P (t / L) R v)

end QG.Scalar.Measurements.Laboratory
