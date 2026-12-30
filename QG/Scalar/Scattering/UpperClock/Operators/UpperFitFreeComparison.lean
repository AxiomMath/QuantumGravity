import QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion

/-! Applied error of the good-overlap map before completing its
defect through the reserve. -/

noncomputable section
open Set Filter
open scoped Topology

namespace QG.Canonical.UpperClock
open ScalarModel Recognition

open private overlapResolution overlapResolution_coordinate overlapInverseRoot
  overlapInverseRoot_bb bounded_overlapCoordinate from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
open private projection_norm_le_one from QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion

variable {H : Hilbert}

private theorem fittedOverlap_source (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) {a : ℝ} (ha : 0 < a) :
    X * goodOverlap X Z hX hZ a = goodOverlap X Z hX hZ a := by
  let S := overlapResolution X Z hX hZ
  let f := overlapInverseRoot (T := X*Z*X) a
  let B := S.bounded f
  let T := X*Z*X
  let Q := goodOverlap X Z hX hZ a
  have hf := overlapInverseRoot_bb (T := X*Z*X) ha
  have hu := bounded_overlapCoordinate X Z
  have hB : Commute (star B) T := by
    have he : B.adjoint = S.bounded (star f) := boundedAdj S hf
    change Commute B.adjoint T
    rw [he]
    have hcoord : S.bounded Subtype.val = T := overlapResolution_coordinate X Z hX hZ
    have hc : Commute (S.bounded (star f)) (S.bounded Subtype.val) := by
      apply ContinuousLinearMap.ext
      intro v
      change S.bounded (star f) (S.bounded Subtype.val v) =
        S.bounded Subtype.val (S.bounded (star f) v)
      rw [boundedMul S (bbStar hf) hu, boundedMul S hu (bbStar hf), mul_comm]
    calc
      _ = S.bounded (star f) * S.bounded Subtype.val :=
        congrArg (fun K : Op H => S.bounded (star f) * K) hcoord.symm
      _ = S.bounded Subtype.val * S.bounded (star f) := hc.eq
      _ = _ := congrArg (fun K : Op H => K * S.bounded (star f)) hcoord
  have hQ : Q = star B * T * B := by
    change goodOverlap X Z hX hZ a = _
    rw [← fittedPartial_initial X Z hX hZ ha]
    change star (Z * X * B) * (Z * X * B) = _
    rw [star_mul, star_mul, hX.1.star_eq, hZ.1.star_eq]
    calc
      _ = star B * (X * (Z * Z) * X) * B := by simp only [mul_assoc]
      _ = _ := by rw [hZ.2]
  have hXT : X * T = T := by simp only [T, ← mul_assoc, hX.2]
  change X * Q = Q
  rw [hQ, hB.eq]
  calc
    _ = (X*T) * star B * B := by simp only [mul_assoc]
    _ = _ := by rw [hXT]

/-- The two overlap errors are bounded by the same applied difference
of the trial and free projections. Both bounds are on the full Hilbert space,
so the comparison applies before selecting any dense free orbit tests. -/
theorem fittedPartial_defects_on_full_space (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let Q := goodOverlap X Z hX hZ a
    let L := fittedPartial X Z hX hZ a
    ∃ C ≥ (0 : ℝ), ∀ v : H.E,
      ‖X v - Q v‖ ≤ C * ‖X v - Z v‖ ∧ ‖X v - L v‖ ≤ C * ‖X v - Z v‖ := by
  dsimp only
  let Q := goodOverlap X Z hX hZ a
  let L := fittedPartial X Z hX hZ a
  let S := overlapResolution X Z hX hZ
  let B := S.bounded (overlapInverseRoot a)
  have hQ := goodOverlap_projection X Z hX hZ a
  have hXQ := fittedOverlap_source X Z hX hZ ha.1
  have hQX : Q * X = Q := by
    have h := congrArg star hXQ
    simpa only [star_mul, hX.1.star_eq, hQ.1.star_eq] using h
  have hLQ : L * Q = L := (fittedPartial_spaces X Z hX hZ ha.1).1
  have hLX : L * X = L := by calc
    _ = (L * Q) * X := by rw [hLQ]
    _ = _ := by rw [mul_assoc, hQX, hLQ]
  obtain ⟨C, hC, hd⟩ := fittedOverlap_defects X Z hX hZ ha
  refine ⟨2 * (1 + C), by positivity, fun v => ?_⟩
  let u := X v
  have hXu : X u = u := DFunLike.congr_fun hX.2 v
  have hQv : Q u = Q v := DFunLike.congr_fun hQX v
  have hLv : L u = L v := DFunLike.congr_fun hLX v
  have hZv : Z (Z v) = Z v := DFunLike.congr_fun hZ.2 v
  have hnX (w : H.E) : ‖X w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using X.le_of_opNorm_le (projection_norm_le_one hX) w
  have hnZ (w : H.E) : ‖Z w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using Z.le_of_opNorm_le (projection_norm_le_one hZ) w
  have hT : ‖u - (X * Z * X) u‖ ≤ ‖u - Z u‖ := by
    change ‖u - X (Z (X u))‖ ≤ _
    calc
      _ = ‖X (u - Z u)‖ := by simp only [map_sub, hXu]
      _ ≤ _ := hnX _
  have huv : ‖u - Z u‖ ≤ 2 * ‖u - Z v‖ := by
    calc
      _ = ‖(u - Z v) - Z (u - Z v)‖ := by rw [map_sub, hZv]; congr 1; abel
      _ ≤ ‖u - Z v‖ + ‖Z (u - Z v)‖ := norm_sub_le _ _
      _ ≤ _ := by
        linarith [hnZ (u - Z v)]
  have hLu : ‖L u - Z u‖ ≤ ‖B u - u‖ := by
    change ‖Z (X (B u)) - Z u‖ ≤ _
    calc
      _ = ‖Z (X (B u - u))‖ := by simp only [map_sub, hXu]
      _ ≤ _ := (hnZ _).trans (hnX _)
  have hd₁ : ‖Q u - u‖ ≤ C * ‖u - Z u‖ :=
    (hd u).1.trans (mul_le_mul_of_nonneg_left hT hC)
  have hd₂ : ‖B u - u‖ ≤ C * ‖u - Z u‖ :=
    (hd u).2.trans (mul_le_mul_of_nonneg_left hT hC)
  change ‖u - Q v‖ ≤ _ ∧ ‖u - L v‖ ≤ _
  constructor
  · rw [← hQv, norm_sub_rev]
    exact hd₁.trans ((mul_le_mul_of_nonneg_left huv hC).trans (by
      nlinarith [norm_nonneg (u - Z v)]))
  · rw [← hLv]
    calc
      _ = ‖(u - Z u) + (Z u - L u)‖ := by congr 1; abel
      _ ≤ ‖u - Z u‖ + ‖Z u - L u‖ := norm_add_le _ _
      _ ≤ (1 + C) * ‖u - Z u‖ := by rw [norm_sub_rev (Z u)]; linarith [hLu.trans hd₂]
      _ ≤ _ := by
        rw [mul_comm (2 : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left huv (by positivity)

end QG.Canonical.UpperClock
