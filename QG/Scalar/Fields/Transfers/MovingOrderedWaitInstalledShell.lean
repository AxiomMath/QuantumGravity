import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalMomentum
import QG.Scalar.Fields.Transfers.MovingOrderedWaitSpectrum
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

/-! The all-occupation collision contributes its measured price, signed
decay and Borel spatial conservation to the installed ordered wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical.CellRegion Canonical.RadialDelay

open private coarseSpatialCut_commutes_multiplier
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
  (F : Profiles) (a start : ℝ) (n : ℕ) {V : Set Space3} (hV : MeasurableSet V)
  (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale n))
  {L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {ι : Type*} (s : Finset ι)
  (rows : ι → MixedCollisionRow (d.windows.stage (scale n))) {χ : ℝ → ℝ}
  (hχ : Measurable χ) {C : ℝ} (hχC : ∀ e, |χ e| ≤ C)

def MovingOrderedWaitShell.guardedOrdinary {H : Hilbert} (A : MovingOrderedWaitShell H) (r : ℝ) : Op H :=
  (A.strongGuard * A.massGate) * A.ordinary r * (A.massGate * A.strongGuard)

include hχ hχC

/-- The complete installed shell uses the same signed free limits and
the same Borel spatial cut as its guarded ordinary branch. -/
theorem movingOrderedWait_installedShell_free_spatial
    (A : MovingOrderedWaitShell x.H) (ϑ : Canonical.LogMass.Cutoff) {S : Set Space3}
    (hS : MeasurableSet S)
    (hO : Canonical.CellFrame.decaysOnFree x (A.guardedOrdinary (scale n)))
    (hP : Commute (A.guardedOrdinary (scale n))
      (x.F.charge.P (Prod.snd ⁻¹' S))) :
    let T := (movingOrderedWait_installPhysicalCollision x d F a start n hV hSoft hL ha s rows χ A).interaction
      (scale n)
    Canonical.CellFrame.decaysOnFree x T ∧ Commute T (x.F.charge.P (Prod.snd ⁻¹' S)) := by
  intro T
  have hEq : T = A.guardedOrdinary (scale n) +
      movingOrderedWait_physicalPairedCollision x d F a start n hV hSoft hL ha s rows χ :=
    movingOrderedWait_installPhysicalCollision_interaction x d F a start n hV hSoft hL ha s rows χ A
  rw [hEq]
  constructor
  · intro out v
    have hEnd : (if out then atTop else atBot : Filter ℝ) ≤ cocompact ℝ := by
      cases out
      · exact atBot_le_cocompact
      · exact atTop_le_cocompact
    have hCollision := movingOrderedWait_physicalPairedCollision_freeDecay x hV d F a start n
      hSoft hL ha s rows ϑ hχ hχC v
    simpa only [add_apply, add_zero] using (hO out v).add (hCollision.mono_left hEnd)
  · exact hP.add_left (movingOrderedWait_physicalPairedCollision_momentum x hV d F a start n
      hSoft hL ha s rows hχ hχC hS)

/-- The separate paid ordinary bound and the measured collision norm
are the only prices needed for a shell of the full free-domain sum. -/
theorem movingOrderedWait_installedShell_bound
    (A : MovingOrderedWaitShell x.H) (hC : 0 ≤ C)
    (hSelf : IsSelfAdjoint (A.guardedOrdinary (scale n)))
    (hSup : let P := trialSoftEnergyProjection x a n
      P * A.guardedOrdinary (scale n) = A.guardedOrdinary (scale n) ∧
      A.guardedOrdinary (scale n) * P = A.guardedOrdinary (scale n))
    {K : ℝ} (hPrice : ‖A.guardedOrdinary (scale n)‖ ≤ K) :
    let T := (movingOrderedWait_installPhysicalCollision x d F a start n hV hSoft hL ha s rows χ A).interaction
      (scale n)
    let P := trialSoftEnergyProjection x a n
    IsSelfAdjoint T ∧ (P * T = T ∧ T * P = T) ∧
      ‖T‖ ≤ K + C^2 * (2 * ∑ e ∈ s, trialAnnularRowPrice (2*a/L) ((rows e).m+2-(rows e).outputHard.card)
        ((rows e).n+2-(rows e).inputHard.card) (rows e).price) := by
  intro T P
  let B := movingOrderedWait_physicalPairedCollision x d F a start n hV hSoft hL ha s rows χ
  have hEq : T = A.guardedOrdinary (scale n) + B :=
    movingOrderedWait_installPhysicalCollision_interaction x d F a start n hV hSoft hL ha s rows χ A
  have hB := movingOrderedWait_physicalPairedCollision_selfAdjoint x d F a start n hV hSoft hL ha
    s rows hχ hχC
  have hBand : P * B = B ∧ B * P = B :=
    movingOrderedWait_collisionSandwich_support x d F a start n χ _
  have hNorm := movingOrderedWait_physicalPairedCollision_norm x d F a start n hV hSoft hL ha
    s rows hχ hC hχC
  rw [hEq]
  refine ⟨hSelf.add hB, ⟨?_, ?_⟩, (norm_add_le _ _).trans (add_le_add hPrice hNorm)⟩
  · rw [mul_add, hSup.1, hBand.1]
  · rw [add_mul, hSup.2, hBand.2]

/-- The literal scattering energy and spatial boundary caps act on the same installed
coefficient, including both unchanged soft lists. -/
theorem movingOrderedWait_installedShell_coarse_boundary
    (A : MovingOrderedWaitShell x.H) (ϑ : Canonical.LogMass.Cutoff) (b : ℝ)
    (hO : Canonical.CellFrame.decaysOnFree x (A.guardedOrdinary (scale n)))
    (hP : Commute (A.guardedOrdinary (scale n)) (coarseSpatialCut x b)) :
    let T := (movingOrderedWait_installPhysicalCollision x d F a start n hV hSoft hL ha s rows χ A).interaction
      (scale n)
    let P := x.F.energy.P (Iic (32*b))
    let B := P*T*P
    Canonical.CellFrame.decaysOnFree x B ∧ Commute B (coarseSpatialCut x b) := by
  intro T P B
  let S : Set Space3 := {p | ‖p‖ < b}
  have hS : MeasurableSet S := measurableSet_lt continuous_norm.measurable measurable_const
  have hTests := movingOrderedWait_installedShell_free_spatial x d F a start n hV hSoft hL ha s rows
    hχ hχC A ϑ hS hO hP
  have hEnergy : Commute P (coarseSpatialCut x b) := by
    change Commute (x.F.energy.P (Iic (32*b))) _
    rw [← boundedInd _ measurableSet_Iic]
    exact (coarseSpatialCut_commutes_multiplier x b (indBB measurableSet_Iic)).symm
  refine ⟨?_, (hEnergy.mul_left hTests.2).mul_left hEnergy⟩
  intro out v
  have ht := (P.continuous.tendsto 0).comp (hTests.1 out (P v))
  rw [map_zero] at ht
  refine ht.congr fun t => ?_
  change P (T (x.F.free t (P v))) = P (T (P (x.F.free t v)))
  rw [show P (x.F.free t v) = x.F.free t (P v) from
    delayFreeCommutation_of_energyProjection x measurableSet_Iic t v]

end QG.Scalar.Fields
