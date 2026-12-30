import QG.Scalar.Geometry.Radial.Evolution.RadialForwardPhysicalEnergy

/-! From a bound for the derivative of the projected velocity in the
order-(m+1) chart to the squared order-m Taylor force. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical.BH.RegularFlow

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

set_option maxHeartbeats 900000 in
/-- A common second-derivative bound on the selected velocity gives a
squared Taylor force of order four in the physical input norm. -/
theorem radial_forward_taylor_force_le {ι : Type*} [Fintype ι]
    {m : ℕ} {u : Amp} (hu : X m u) {S : Set Phase} (hS : Convex ℝ S)
    (hZero : 0 ∈ S) (hInput : coordinates m u ∈ S)
    {F : Phase → ι → SpatialL2}
    (hF : ∀ p ∈ S, DifferentiableAt ℝ F p)
    (hDF : ∀ p ∈ S, DifferentiableAt ℝ (fderiv ℝ F) p)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ p ∈ S, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ C) :
    (∑ i, ‖(F (coordinates m u) - F 0 - fderiv ℝ F 0 (coordinates m u)) i‖ ^ 2) ≤
      (Fintype.card ι : ℝ) * C ^ 2 * xNorm m u ^ 4 := by
  let v := coordinates m u
  let D := fderiv ℝ F
  let G (p : Phase) := F p - D 0 p
  have hSegment : segment ℝ (0 : Phase) v ⊆ S := hS.segment_subset hZero hInput
  have hd (p : Phase) (hp : p ∈ segment ℝ (0 : Phase) v) :
      HasFDerivAt G (D p - D 0) p :=
    (hF p (hSegment hp)).hasFDerivAt.sub (D 0).hasFDerivAt
  have hn (p : Phase) (hp : p ∈ segment ℝ (0 : Phase) v) : ‖D p - D 0‖ ≤ C * ‖v‖ := by
    have hb := hS.norm_image_sub_le_of_norm_fderiv_le hDF hBound hZero (hSegment hp)
    have hpv : ‖p‖ ≤ ‖v‖ := by simpa only [sub_zero] using norm_sub_le_of_mem_segment hp
    exact (by simpa only [D, sub_zero] using hb : ‖D p - D 0‖ ≤ C * ‖p‖).trans
      (mul_le_mul_of_nonneg_left hpv hC)
  have h := (convex_segment (0 : Phase) v).norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (hd p hp).differentiableAt)
    (fun p hp => by rw [(hd p hp).fderiv]; exact hn p hp)
    (left_mem_segment ℝ (0 : Phase) v) (right_mem_segment ℝ (0 : Phase) v)
  have hG : G v - G 0 = F v - F 0 - D 0 v := by
    dsimp only [G]
    rw [map_zero, sub_zero]
    abel
  rw [hG, sub_zero, mul_assoc, ← pow_two] at h
  have hX := coordinates_norm_le_xNorm hu
  have hNorm : ‖F v - F 0 - D 0 v‖ ≤ C * xNorm m u ^ 2 :=
    h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hX 2) hC)
  calc
    _ ≤ ∑ _i : ι, (C * xNorm m u ^ 2) ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (F v - F 0 - D 0 v) i).trans hNorm) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end QG.Scalar.Geometry.Dirichlet
