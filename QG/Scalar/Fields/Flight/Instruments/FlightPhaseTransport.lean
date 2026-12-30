import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
import QG.Scalar.Fields.Flight.Instruments.FlightAdjoint

/-! Moving the character on a returned letter and its adjoint. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Witness
open private flightUnitary from QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
open private adjoint_unitaryOp pullOp_adjoint from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

set_option autoImplicit false

private theorem flight_cis_dist (a b : ℝ) : ‖cis b - cis a‖ ≤ |a-b| := by
  have h : cis (a-b) * cis b = cis a := by
    simp only [cis,← Complex.exp_add,← mul_add,← Complex.ofReal_add,sub_add_cancel]
  rw [norm_sub_rev,← h,← sub_one_mul,norm_mul]
  simpa only [cis,Complex.norm_exp_I_mul_ofReal,mul_one,Real.norm_eq_abs] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b)

/-- The error charged to either orientation is linear in the phase
change on the actual compact column. -/
theorem flight_phase_transport {c : Constants} {x : Realized c} (w : Field x)
    (z : Label) (l t : ℝ) (f : Amp) (D : Op x.H) (v : x.H.E) (a b : ℝ) {δ η : ℝ}
    (h : |a-b| ≤ δ) :
    let T := (faceFlight w z l t).pull (unitaryOp (w.W (dilate l f)))
    ‖(cis a • T) v - D v‖ ≤ η ∧ ‖(cis a • T).adjoint v - D.adjoint v‖ ≤ η →
    ‖(cis b • T) v - D v‖ ≤ δ*‖v‖ + η ∧
      ‖(cis b • T).adjoint v - D.adjoint v‖ ≤ δ*‖v‖ + η := by
  intro T hFit
  have hd := (flight_cis_dist a b).trans h
  have hBound (p q : ℂ) (r s : x.H.E) (hp : ‖q-p‖ ≤ δ) (hr : ‖r‖ = ‖v‖)
      (hs : ‖p • r - s‖ ≤ η) : ‖q • r - s‖ ≤ δ*‖v‖ + η := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p • r) _).trans (add_le_add ?_ hs)
    rw [← sub_smul,norm_smul,hr]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hU (u : Unitary x.H x.H) : ‖(faceFlight w z l t).pull (unitaryOp u) v‖ = ‖v‖ := by
    rw [faceFlight,rotationPull]
    let V := flightUnitary w z l t
    change ‖V.symm (u (V v))‖ = _
    rw [V.symm.norm_map,u.norm_map,V.norm_map]
  refine ⟨hBound _ _ _ _ hd (hU _) hFit.1,?_⟩
  have hAdj (p : ℂ) : (p • T).adjoint = star p •
      (faceFlight w z l t).pull (unitaryOp (w.W (dilate l f)).symm) := by
    simp only [T,faceFlight,rotationPull]
    rw [← ContinuousLinearMap.star_eq_adjoint,star_smul,
      ContinuousLinearMap.star_eq_adjoint,pullOp_adjoint,adjoint_unitaryOp]
  have hStar : ‖star (cis b) - star (cis a)‖ ≤ δ := by
    rw [← star_sub,norm_star]
    exact hd
  have hv := hFit.2
  rw [hAdj] at hv ⊢
  exact hBound _ _ _ _ hStar (hU _) hv

end QG.Scalar.Fields
