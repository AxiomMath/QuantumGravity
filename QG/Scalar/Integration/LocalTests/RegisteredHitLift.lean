import QG.Scalar.Integration.LocalTests.RegisteredHitCompression

/-! Tensor extension of the nearby hit bound on a closed band subspace. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Canonical.RadialDelay Boson Recognition
open Scattering.RadialRegistration (base)
open RegisteredSplitting.ColourSeries (bandSpace bandLift bandLift_norm_le)

open private positionCoord from QG.Canonical.RadialDelay
open private split from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The continuous linear spin-coordinate map at a fixed particle count. -/
def hitCoordMap {c : Constants} (x : Realized c) (n : ℕ) :
    x.H.E →L[ℂ] PiLp 2 (fun _ : Spins n => Lp ℂ 2 (volume : Measure (Position n))) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s : Spins n => positionCoord x s))

@[simp] theorem hitCoordMap_apply {c : Constants} (x : Realized c) (n : ℕ)
    (v : x.H.E) : hitCoordMap x n v = hitCoord x n v := rfl

private theorem pull_defect {H K L : Hilbert} (S : Split H K L) (B P : Op K) :
    S.right.pull ((1 - B) * P) = (1 - S.right.pull B) * S.right.pull P := by
  calc
    _ = S.right.pull (1 - B) * S.right.pull P := by
      apply onTotal (Witness.pairTotal S)
      rintro ⟨u, v⟩
      simp only [mul_apply_eq_comp, Split.second]
    _ = _ := by rw [map_sub, S.right.total]

/-- A relative error bound on a closed band subspace gives the same
operator-norm bound on its lifted projection with arbitrary spectators. -/
theorem hitCompression_lift (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (g : Bump) (D : ℝ) (K : Submodule ℂ (bandSpace c V).E) [CompleteSpace K]
    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ v ∈ K, ‖v - nearbyBand c V g D v‖ ≤ ε * ‖v‖) :
    ‖(1 - nearbyLift c hV g D) * bandLift c hV K.starProjection‖ ≤ ε := by
  let B := nearbyBand c V g D
  let P := K.starProjection
  let T : Op (bandSpace c V) := (1 - B) * P
  have hT : ‖T‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound T he
    intro v
    change ‖(1 - B) (P v)‖ ≤ ε * ‖v‖
    rw [sub_apply, one_apply_eq_self]
    exact (h (P v) (K.starProjection_apply_mem v)).trans
      (mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le v) he)
  have hLift : bandLift c hV T = (1 - nearbyLift c hV g D) * bandLift c hV P :=
    pull_defect (split (x := base c) hV) B P
  rw [← hLift]
  exact (bandLift_norm_le hV T).trans hT

end QG.Scalar.Integration.RegisteredNearby
