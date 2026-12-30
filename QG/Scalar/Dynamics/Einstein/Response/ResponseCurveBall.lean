import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveEnergy
import QG.Scalar.Dynamics.Einstein.Rotations.RotationFit

/-! A closed strength interval with vanishing third-derivative cost at every mark. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields
open Canonical.RadialDelay (Windows)
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

set_option autoImplicit false

/-- The half width lies inside the regularity interval and still shrinks at a subpower rate. -/
theorem response_control_ball (c : Constants) (W : Windows) (a : TestsAtMarks)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {X : History → ℕ → ℝ → Amp}
    (h : ∀ d, ResponseCurve (responseRoot W ∘ L) (X d)) :
    ResponseControlBall a L (fun n => responseWidth (responseRoot W (L n)) / 2)
      (fun n d u => toEnergy c (X d n u)) := by
  let G := responseRoot W ∘ L
  let r (n : ℕ) := responseWidth (G n) / 2
  change ResponseControlBall a L r _
  have hG : Tendsto G atTop atTop := response_root_large W hL
  have hWidth (n : ℕ) : 0 < responseWidth (G n) :=
    response_width_pos (response_root_one W (L n))
  have hInside {n : ℕ} {u : ℝ} (hu : u ∈ Icc (-r n) (r n)) : |u| < responseWidth (G n) :=
    (abs_le.mpr hu).trans_lt (half_lt_self (hWidth n))
  refine ⟨.of_forall (fun n => half_pos (hWidth n)), ?_, ?_, ?_⟩
  · simpa only [zero_div] using (response_width_small hG).div_const 2
  · have hSlow : subpower atTop L G 0 := response_root_slow W hL
    have hCube := closing_pair_subpower_mul hL hSlow (closing_pair_subpower_mul hL hSlow hSlow)
    simpa only [r, responseWidth, inv_div, div_inv_eq_mul, pow_succ, pow_zero, one_mul, mul_assoc] using
      closing_pair_subpower_mul hL (response_constant_cost hL 2) hCube
  · intro mark _
    obtain ⟨D, _, hp⟩ := (h mark.1).energy c
    refine ⟨hp.mono (fun n hn u hu => (hn u (hInside hu)).smooth), fun n => D * G n ^ 2,
      hp.mono (fun n hn u hu => (hn u (hInside hu)).third), ?_⟩
    simpa only [r, mul_div_assoc, mul_assoc, zero_div, mul_zero] using
      (((response_width_cost hG).const_mul D).div_const 2)

end QG.Scalar.Dynamics.Einstein
