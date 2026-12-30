import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy

/-! Uniform scale bounds on the smooth physical tracking segment. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_smul x_add x_smul xNorm_add_le xNorm_nonneg xNorm_smul)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- The segment stays in the smooth ball and its order-zero norm stays
above half the reference floor, giving one bound for the squared scale. -/
theorem orbit_tracking_segment {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ∃ K ≥ (0 : ℝ), ∀ {p q : Amp}, SmoothEnergy p → SmoothEnergy q →
      xNorm 6 p ≤ r/2 → xNorm 6 q ≤ r/2 → normAmp (p - q) ≤ d/2 → d ≤ normAmp q →
      ∀ s ∈ Icc (0 : ℝ) 1,
        let x := q + s • (p - q)
        SmoothEnergy x ∧ xNorm 6 x ≤ r ∧
          newtonPoint x = newtonPoint q + s • (newtonPoint p - newtonPoint q) ∧
          (∀ {R : ℝ}, 1 ≤ R → xNorm 0 x * R^6 = xNorm 6 x → R^2 ≤ K) := by
  refine ⟨r / (d/2), div_nonneg hr.le (half_pos hd).le, ?_⟩
  intro p q hp hq hpBound hqBound hDistance hFloor s hs x
  have hDiff : SmoothEnergy (p - q) := fun m => x_sub (hp m) (hq m)
  have hStep : SmoothEnergy (s • (p - q)) := fun m => x_smul s (hDiff m)
  have hx : SmoothEnergy x := fun m => x_add (hq m) (hStep m)
  have hOne : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hBall : xNorm 6 x ≤ r := by
    have hTerm : x = (1 - s) • q + s • p := by
      change q + s • (p - q) = _
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hTerm]
    refine (xNorm_add_le (x_smul (1 - s) (hq 6)) (x_smul s (hp 6))).trans ?_
    rw [xNorm_smul (1 - s) (hq 6), xNorm_smul s (hp 6), abs_of_nonneg hOne, abs_of_nonneg hs.1]
    calc
      _ ≤ (1 - s) * (r/2) + s * (r/2) := add_le_add
        (mul_le_mul_of_nonneg_left hqBound hOne) (mul_le_mul_of_nonneg_left hpBound hs.1)
      _ = r/2 := by ring
      _ ≤ r := half_le_self hr.le
  have hPoint : newtonPoint x = newtonPoint q + s • (newtonPoint p - newtonPoint q) := by
    change newtonPoint (q + s • (p - q)) = _
    rw [newton_point_add (hq 2) (hStep 2), ← newton_point_sub (hp 2) (hq 2)]
    simp only [newtonPoint, coordinates_smul s (hDiff 2), map_smul]
  refine ⟨hx, hBall, hPoint, ?_⟩
  intro R hR hScale
  have hStepBound : xNorm 0 (s • (p - q)) ≤ d/2 := by
    rw [xNorm_smul s (hDiff 0), abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (xNorm_nonneg 0 (p - q)) hs.2).trans
      (by simpa only [xNorm_zero_eq_normAmp] using hDistance)
  have hReverse : xNorm 0 q ≤ xNorm 0 x + xNorm 0 (s • (p - q)) := by
    simpa only [x, add_sub_cancel_right] using xNorm_sub_le_add (hx 0) (hStep 0)
  have hLow : d/2 ≤ xNorm 0 x := by
    have hFloor' : d ≤ xNorm 0 q := by simpa only [xNorm_zero_eq_normAmp] using hFloor
    linarith only [hFloor', hReverse, hStepBound]
  calc
    R^2 ≤ R^6 := pow_le_pow_right₀ hR (by decide)
    _ ≤ r / (d/2) := (le_div_iff₀ (half_pos hd)).mpr (calc
      R^6 * (d/2) ≤ R^6 * xNorm 0 x :=
        mul_le_mul_of_nonneg_left hLow (pow_nonneg (zero_le_one.trans hR) 6)
      _ = xNorm 0 x * R^6 := mul_comm _ _
      _ = xNorm 6 x := hScale
      _ ≤ r := hBall)

end QG.Scalar.Dynamics.Einstein
