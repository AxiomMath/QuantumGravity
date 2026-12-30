import QG.Canonical.BlackHoles.Launch
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! The native input band of the compressed clock spectrum. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Recognition
open Scalar.Fields (bounded_commutes_of_events)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

private theorem lineBand_event_project (d : Canonical.BH.Compression x J s) (j : ℕ) :
    IsStarProjection (d.C.P (Icc (r j / 2) (2 * r j))) := by
  let S := Icc (r j / 2) (2 * r j)
  have hS : MeasurableSet S := measurableSet_Icc
  exact ⟨(d.C.inter S S hS hS).symm.trans (congrArg d.C.P (inter_self S)), d.C.symm S hS⟩

/-- The native band is the product of the commuting event and compression projections. -/
theorem lineBand_project (d : Canonical.BH.Compression x J s) (j : ℕ) :
    IsStarProjection (Canonical.BH.bandProject d j) :=
  (lineBand_event_project d j).mul ⟨d.projected.2.1, d.projected.1⟩
    (d.form.2.2.1 _ measurableSet_Icc).symm

theorem lineBand_supported (d : Canonical.BH.Compression x J s) (j : ℕ) :
    d.C.P (Icc (r j / 2) (2 * r j)) * Canonical.BH.bandProject d j =
      Canonical.BH.bandProject d j := by
  let Q := d.C.P (Icc (r j / 2) (2 * r j))
  change Q * (Q * d.P) = Q * d.P
  rw [← mul_assoc, (lineBand_event_project d j).isIdempotentElem.eq]

theorem lineBand_phase_commute (d : Canonical.BH.Compression x J s) (j : ℕ) (t : ℝ) :
    Commute (d.C.bounded (forward 1 (-t))) (Canonical.BH.bandProject d j) := by
  let S := Icc (r j / 2) (2 * r j)
  let W := d.C.bounded (forward 1 (-t))
  have hS : MeasurableSet S := measurableSet_Icc
  have hProjection : Commute d.P W :=
    bounded_commutes_of_events d.C d.P d.form.2.2.1 (forwardBB 1 (-t))
  have hEvent : Commute (d.C.P S) W := by
    apply ContinuousLinearMap.ext
    intro v
    change d.C.P S (W v) = W (d.C.P S v)
    dsimp only [W]
    rw [← boundedInd d.C hS, boundedMul d.C (indBB hS) (forwardBB _ _),
      boundedMul d.C (forwardBB _ _) (indBB hS), mul_comm]
  exact (hEvent.mul_left hProjection).symm

end QG.Scalar.Integration.RegisteredClockBlocks
