import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalTransfer
import QG.Scalar.Fields.Transfers.MovingOrderedWaitShell
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickTransfer

/-! Install the full mixed collision in the selected ordered shell with
the original taper, annular cap and hard-count projection. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion Canonical.RadialDelay
open private collisionScale_ge_one collisionSoftCap_nonneg
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalSum

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
  (F : Profiles) (a start : ℝ) (n : ℕ) {V : Set Space3} (hV : MeasurableSet V)
  (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale n))
  {L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {ι : Type*} (s : Finset ι)
  (rows : ι → MixedCollisionRow (d.windows.stage (scale n))) (χ : ℝ → ℝ)

/-- The collision row and its two physical endpoint multipliers fill
the three corresponding slots of the ordered interaction. -/
def movingOrderedWait_installPhysicalCollision (A : MovingOrderedWaitShell x.H) :
    MovingOrderedWaitShell x.H :=
  { A with
    hardProjection := movingOrderedWait_collisionProjection x d F a start n
    ordinaryWindow := x.F.energy.bounded (fun e => (χ (e / scale n) : ℂ))
    collision := movingOrderedWait_separatedCollisionPaired x.F hV hSoft (B := 2*a/L)
      (collisionScale_ge_one n) (collisionSoftCap_nonneg a hL ha) s rows }

theorem movingOrderedWait_installPhysicalCollision_interaction (A : MovingOrderedWaitShell x.H) :
    (movingOrderedWait_installPhysicalCollision x d F a start n hV hSoft hL ha s rows χ A).interaction (scale n) =
      (A.strongGuard * A.massGate) * A.ordinary (scale n) * (A.massGate * A.strongGuard) +
        movingOrderedWait_physicalPairedCollision x d F a start n hV hSoft hL ha s rows χ := rfl

/-- The installed interaction inherits the collision's transfer width
once the separate ordinary term obeys the same bound. This gives
the exact polynomial comparison at a shared upper energy cap. -/
theorem movingOrderedWait_installPhysicalCollision_cap_pow (A : MovingOrderedWaitShell x.H)
    (ϑ : Canonical.LogMass.Cutoff) (hχ : Measurable χ) {C D : ℝ} (hχC : ∀ e, |χ e| ≤ C)
    (hD : 0 ≤ D) (hR : D^2 ≤ scale n)
    (hRows : ∀ i ∈ s, c.hbar * max ((rows i).m+2 : ℕ) ((rows i).n+2 : ℕ) * (rows i).radius +
      8 * |c.hbar| * (rows i).l ≤ D)
    (hA : TrialTransferUp x.F.energy
      ((A.strongGuard * A.massGate) * A.ordinary (scale n) * (A.massGate * A.strongGuard))
      (Real.sqrt (scale n))) (b E : ℝ) (m : ℕ)
    (hCap : b + (m : ℝ) * Real.sqrt (scale n) ≤ E) :
    let T := (movingOrderedWait_installPhysicalCollision x d F a start n hV hSoft hL ha s rows χ A).interaction
      (scale n)
    (x.F.energy.P (Iic E) * T * x.F.energy.P (Iic E))^m * x.F.energy.P (Iic b) =
      T^m * x.F.energy.P (Iic b) := by
  intro T
  have hCollision := (movingOrderedWait_physicalPairedCollision_shell x hV d F a start n hSoft hL ha
    s rows ϑ hχ hχC hD hR hRows).2.2.2.1
  have hT : TrialTransferUp x.F.energy T (Real.sqrt (scale n)) := by
    rw [show T = _ from movingOrderedWait_installPhysicalCollision_interaction
      x d F a start n hV hSoft hL ha s rows χ A]
    exact hA.add hCollision
  exact hT.compressed_pow (Real.sqrt_nonneg _) b E m hCap

end QG.Scalar.Fields
