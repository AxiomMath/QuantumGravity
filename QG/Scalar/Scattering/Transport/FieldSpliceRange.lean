import QG.Scalar.Scattering.Reserves.PhysicalDirectionRealSplice

/-! The initial defect of the selected splice is mapped into the reserve. -/

noncomputable section

open Function TopologicalSpace

namespace QG.Scalar.Scattering.DirectionReal

open private AnnularFrame.conjugationFixed AnnularFrame.conjugationFixed_complete
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularConjugateBasis
open private ext_on_fixed from QG.Scalar.Scattering.Reserves.PhysicalDirectionRealOperators
open private restrictSpliceData from QG.Scalar.Scattering.Reserves.PhysicalDirectionRealSplice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
attribute [local instance] AnnularFrame.conjugationFixed_complete

/-- The complex splice sends the trial defect orthogonal to the reserve and
the retained overlap into the reserve. -/
theorem splice_initialDefect_range (C : H ≃ₗᵢ⋆[ℂ] H) (hCC : Involutive C)
    (D : ReserveSpliceData ℂ H) (h : SpliceInputs C D) :
    D.reserve * (splice C hCC D h * (D.trial - D.reserve - D.retained)) =
      splice C hCC D h * (D.trial - D.reserve - D.retained) := by
  let R := restrictSpliceData C hCC D h
  have hR : R.reserve * (R.splice * R.initialDefect) = R.splice * R.initialDefect := by
    let F := (R.reserve - 1).ker
    have hspan : (Submodule.span ℝ (Set.range R.first)).topologicalClosure ≤ F := by
      apply Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr ?_) (R.reserve - 1).isClosed_ker
      rintro _ ⟨i, rfl⟩
      change R.reserve (R.first i) - R.first i = 0
      exact sub_eq_zero.mpr (R.first_reserve i)
    apply ContinuousLinearMap.ext
    intro u
    have hu := hspan (R.splice_initialDefect_range ⟨u, rfl⟩)
    change R.reserve ((R.splice * R.initialDefect) u) - (R.splice * R.initialDefect) u = 0 at hu
    exact sub_eq_zero.mp hu
  have hreserve : extend C hCC R.reserve = D.reserve :=
    extend_restrict C hCC D.reserve h.reserve
  have hdefect : extend C hCC R.initialDefect = D.trial - D.reserve - D.retained := by
    apply ext_on_fixed C hCC
    intro u
    rw [extend_apply_fixed]
    rfl
  change D.reserve * (extend C hCC R.splice * (D.trial - D.reserve - D.retained)) =
    extend C hCC R.splice * (D.trial - D.reserve - D.retained)
  simpa only [extend_mul, hreserve, hdefect] using congrArg (extend C hCC) hR

end QG.Scalar.Scattering.DirectionReal
