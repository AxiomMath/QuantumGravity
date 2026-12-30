import QG.Scalar.Fields.Flight.Columns.FlightFrameRotatedNorm

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem flight_frame_free_price :
    ∃ C ≥ (1:ℝ), ∀ {L : ℝ}, 0 ≤ L →
    ∀ {q p : Component → Function3} {a : Component → Axis → Function3} {g : Function3},
    MemLp g 2 volume → lpNorm g 2 volume ≤ L →
    (∀ᵐ x ∂volume, ∀ i, ‖q i x‖ ≤ ‖g x‖ ∧ ‖p i x‖ ≤ ‖g x‖ ∧ ∀ k, ‖a i k x‖ ≤ ‖g x‖) →
    ∀ {w : Amp}, SmoothEnergy w →
    let z := vectorField w
    |∫ x, ∑ i, (q i x * position z i x +
      (p i x * velocity z i x + ∑ k, a i k x * partialD (position z i) k x))| ≤
        C * L * (xNorm 2 z + xNorm 3 w) := by
  obtain ⟨C, hC, hRot⟩ := flight_frame_rotated_norm
  refine ⟨C, hC, ?_⟩
  intro L hL q p a g hg hgBound hcoeff w hw z
  let b (x : Space3) := ∑ i : Component, (‖position z i x‖ +
    (‖velocity z i x‖ + ∑ k, ‖partialD (position z i) k x‖))
  let e (x : Space3) := ∑ i : Component, (q i x * position z i x +
    (p i x * velocity z i x + ∑ k, a i k x * partialD (position z i) k x))
  have hb : MemLp b 2 volume ∧ lpNorm b 2 volume ≤ C * (xNorm 2 z + xNorm 3 w) := hRot hw
  have he : ∀ᵐ x ∂volume, ‖e x‖ ≤ ‖g x‖ * b x := by
    filter_upwards [hcoeff] with x hx
    simp only [e, b, Finset.mul_sum, mul_add]
    refine norm_sum_le_of_le _ fun i _ => ?_
    obtain ⟨hq, hp, ha⟩ := hx i
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    · refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le_of_le _ fun k _ => ?_))
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)
  obtain ⟨hInt, hBound⟩ := spatial_holder_pair hg.norm hb.1
  rw [lpNorm_norm hg.aestronglyMeasurable] at hBound
  change |∫ x, e x| ≤ C * L * (xNorm 2 z + xNorm 3 w)
  calc
    _ ≤ ∫ x, ‖e x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm e
    _ ≤ ∫ x, ‖g x‖ * b x :=
      integral_mono_of_nonneg (.of_forall fun x => norm_nonneg (e x)) hInt he
    _ ≤ L * (C * (xNorm 2 z + xNorm 3 w)) :=
      (le_abs_self _).trans (hBound.trans (mul_le_mul hgBound hb.2 lpNorm_nonneg hL))
    _ = _ := by ring

end QG.Scalar.Fields
