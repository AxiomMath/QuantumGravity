import QG.Scalar.Laboratory.Dials.LabLowWaitComparison
import QG.Scalar.Laboratory.Dials.LabTriangleMoved

/-! Global continuity of the actual low wait with the installed
triangle. At degenerate shapes the original smooth cutoff kills the
interaction on an open neighborhood. -/

noncomputable section

open NormedSpace Set
open scoped Topology

namespace QG.Scalar.Laboratory.LabTriangle
open ScalarModel Canonical.Timing ContinuousLinearMap Recognition
open ScalarModel.Lab (Forty gram determinant moved)

open private labCircle_rescale_selfAdjoint from QG.Scalar.Laboratory.Dials.LabCircleComparison
open private movedUnitary moved_eq movedUnitary_continuous movedUnitary_symm_continuous
  from QG.Scalar.Laboratory.Dials.LabTriangleMoved

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

/-- The local frame can degenerate away from the installed centres.
The original shape cutoff gives global continuity in the position
variable, even for a continuous position-dependent input column. -/
theorem labLowWait_continuous_of_triangle (U : StockBand A j ε) (hB : U.B = LabTriangle.triangle)
    (a : ℝ) {v : Forty → x.H.E} (hv : Continuous v) :
    Continuous (fun X => lowWait U X a (v X)) := by
  let f (X : Forty) := lowWait U X a (v X)
  let K := (-(physicalS j)⁻¹ : ℝ) • U.d
  let hK : IsSelfAdjoint K := labCircle_rescale_selfAdjoint U.symmetry.1 _
  let β (X : Forty) := a * U.B.ζ (gram X)
  have hβ : Continuous β := continuous_const.mul ((U.B.smooth.1 0).continuous.comp LabTriangle.gram_continuous)
  have he (X : Forty) :
      f X = movedUnitary x (physicalS j) X
        (faceClippedUnitary K hK (β X) ((movedUnitary x (physicalS j) X).symm (v X))) := by
    let u := movedUnitary x (physicalS j) X
    have hv₀ : moved x U.B (physicalS j) X (u.symm (v X)) = v X := by
      rw [hB, moved_eq]
      exact u.apply_symm_apply _
    calc
      f X = lowWait U X a (moved x U.B (physicalS j) X (u.symm (v X))) :=
        congrArg (lowWait U X a) hv₀.symm
      _ = _ := by
        simpa only [hB, moved_eq, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, β, u] using
            labLowWait_eq_moved U X a (u.symm (v X))
  have hOn : ContinuousOn f LabTriangle.good := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun X : LabTriangle.good => f X)
    simp_rw [he]
    apply continuousAction (fun X : LabTriangle.good => movedUnitary x (physicalS j) X)
      (movedUnitary_continuous x (physicalS j))
    apply continuousAction (fun X : LabTriangle.good => faceClippedUnitary K hK (β X))
    · intro z
      have hz : Continuous (fun b => faceClippedUnitary K hK b z) :=
        continuous_iff_continuousAt.mpr fun b =>
          (faceClippedUnitary_deriv K hK z b).continuousAt
      exact hz.comp (hβ.comp continuous_subtype_val)
    · exact continuousAction (fun X : LabTriangle.good => (movedUnitary x (physicalS j) X).symm)
        (movedUnitary_symm_continuous x (physicalS j)) (hv.comp continuous_subtype_val)
  refine continuous_iff_continuousAt.mpr fun X => ?_
  by_cases hx : X ∈ LabTriangle.good
  · exact (hOn X hx).continuousAt (LabTriangle.good_open.mem_nhds hx)
  · have hDet : Continuous (fun X : Forty => determinant (gram X)) := by
      have hCoord (i : Fin 3) : Continuous (fun X : Forty => gram X i) :=
        (continuous_apply i).comp LabTriangle.gram_continuous
      exact ((hCoord 0).mul (hCoord 1)).sub ((hCoord 2).pow 2)
    have hx' : determinant (gram X) < (1:ℝ)/4 := by
      exact (le_of_not_gt hx).trans_lt (by norm_num)
    have hNear : ∀ᶠ Y in 𝓝 X, determinant (gram Y) < (1:ℝ)/4 :=
      hDet.continuousAt (x := X) |>.eventually (gt_mem_nhds hx')
    have hEq : f =ᶠ[𝓝 X] v := hNear.mono fun Y hy => by
      have hz : U.B.ζ (gram Y) = 0 := by
        rw [hB]
        exact LabTriangle.cutoff_zero _ (Or.inl hy.le)
      simp [f, lowWait, hz]
    exact hv.continuousAt.congr hEq.symm

end QG.Scalar.Laboratory.LabTriangle
