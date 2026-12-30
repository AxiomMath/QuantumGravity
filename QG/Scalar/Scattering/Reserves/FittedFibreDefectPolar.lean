import QG.Scalar.Scattering.Reserves.PhysicalDirectionNormalization
import QG.Scalar.Scattering.Reserves.MeasuredFourReserveCellSplice
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitFreeComparison

/-! A single overlap threshold gives a norm bound for every fibre and
class. The bound is preserved under transport back to the Cartesian fibre. -/

noncomputable section
open Set Filter QG.ScalarModel QG.Recognition QG.Canonical QG.Spectral QG.Scalar.Binding
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open UpperClock
open BindingSourceBundle (InternalFibre)
open private overlapResolution overlapResolution_coordinate overlapInverseRoot overlapInverseRoot_bb
  overlapDefect overlapDefect_bb overlapDefect_eq overlapEvent overlapEvent_measurable overlap_selfAdjoint
  bounded_overlapCoordinate from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
open private boundedSub bbSub from QG.Spectral.Continuous
open private fittedOverlap_source from QG.Scalar.Scattering.UpperClock.Operators.UpperFitFreeComparison
open private partial_mul_initial from QG.Scalar.Scattering.Reserves.ReserveSplice

private def overlapMultiplierBound (a : ℝ) : ℝ := max (Real.sqrt a)⁻¹ (1 - a)⁻¹

private theorem overlapMultiplierBound_nonneg (a : ℝ) :
    0 ≤ overlapMultiplierBound a :=
  (inv_nonneg.mpr (Real.sqrt_nonneg a)).trans (le_max_left _ _)

private theorem overlapDefect_norm_bound {H : Hilbert} {T : Op H} {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (root : Bool) (z : spectrum ℂ T) :
    ‖overlapDefect a root z‖ ≤ overlapMultiplierBound a := by
  let s := Real.sqrt z.val.re
  by_cases hz : z ∈ overlapEvent a
  · have hs : 0 < Real.sqrt a := Real.sqrt_pos_of_pos ha.1
    have hs' := Real.sqrt_le_sqrt hz
    have h0 : 0 ≤ s := Real.sqrt_nonneg _
    cases root
    · simp only [overlapDefect, hz, ite_true, Bool.false_eq_true, ite_false, norm_zero]
      exact overlapMultiplierBound_nonneg a
    · rw [overlapDefect, ite_eq_left hz, ite_eq_left rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      apply le_trans _ (le_max_left _ _)
      apply inv_anti₀ hs (hs'.trans _)
      nlinarith [sq_nonneg s]
  · have hz' : z.val.re < a := lt_of_not_ge hz
    rw [overlapDefect, ite_eq_right hz, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [ha.2]))]
    exact (inv_anti₀ (by linarith [ha.2]) (by linarith)).trans (le_max_right _ _)

private theorem fittedOverlap_uniform_defects {H : Hilbert} (X Z : Op H)
    (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (v : H.E) :
    let S := overlapResolution X Z hX hZ
    let B := S.bounded (overlapInverseRoot a)
    ‖goodOverlap X Z hX hZ a v - v‖ ≤ overlapMultiplierBound a * ‖v - (X * Z * X) v‖ ∧
      ‖B v - v‖ ≤ overlapMultiplierBound a * ‖v - (X * Z * X) v‖ := by
  dsimp only
  let T := X * Z * X
  let S := overlapResolution X Z hX hZ
  have h (root : Bool) :
      S.bounded (if root then overlapInverseRoot a else ind (overlapEvent a)) v - v =
        S.bounded (overlapDefect a root) (v - T v) := by
    have hf : IsBoundedBorel (if root then overlapInverseRoot (T := T) a else ind (overlapEvent a)) := by
      cases root
      · exact indBB (overlapEvent_measurable T a)
      · exact overlapInverseRoot_bb ha.1
    have hu := bounded_overlapCoordinate X Z
    have he : S.bounded Subtype.val v = T v :=
      DFunLike.congr_fun (overlapResolution_coordinate X Z hX hZ) v
    calc
      _ = S.bounded ((if root then overlapInverseRoot a else ind (overlapEvent a)) - 1) v := by
        rw [boundedSub S hf bbOne, boundedOne S v]
      _ = _ := by
        rw [overlapDefect_eq (overlap_selfAdjoint X Z hX hZ) ha,
          ← boundedMul S (overlapDefect_bb ha root) (bbSub bbOne hu),
          boundedSub S bbOne hu, boundedOne S v, he]
  have hBound (root : Bool) : ‖S.bounded (overlapDefect a root)‖ ≤ overlapMultiplierBound a :=
    boundedNorm S (overlapDefect_bb ha root) (overlapMultiplierBound_nonneg a) (overlapDefect_norm_bound ha root)
  have he : goodOverlap X Z hX hZ a v = S.bounded (ind (overlapEvent a)) v :=
    DFunLike.congr_fun (boundedInd S (overlapEvent_measurable T a)).symm v
  have h0 : goodOverlap X Z hX hZ a v - v = S.bounded (overlapDefect a false) (v - T v) :=
    (congrArg (· - v) he).trans (h false)
  change ‖goodOverlap X Z hX hZ a v - v‖ ≤ _ ∧ ‖S.bounded (overlapInverseRoot a) v - v‖ ≤ _
  rw [h0, show S.bounded (overlapInverseRoot a) v - v = _ from h true]
  exact ⟨(S.bounded (overlapDefect a false)).le_of_opNorm_le (hBound false) _,
    (S.bounded (overlapDefect a true)).le_of_opNorm_le (hBound true) _⟩

private def overlapAppliedBound (a : ℝ) : ℝ := 2 * (1 + overlapMultiplierBound a)

private theorem overlapAppliedBound_nonneg (a : ℝ) : 0 ≤ overlapAppliedBound a := by
  unfold overlapAppliedBound
  linarith [overlapMultiplierBound_nonneg a]

/-- The comparisons on the full space use a constant independent of both
projections and the Hilbert space. -/
theorem fittedPartial_uniform_applied_defects {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (0 : ℝ), ∀ {H : Hilbert} (X Z : Op H) (hX : CellFrame.IsProjection X)
      (hZ : CellFrame.IsProjection Z) (v : H.E),
      ‖X v - goodOverlap X Z hX hZ a v‖ ≤ C * ‖X v - Z v‖ ∧
      ‖X v - fittedPartial X Z hX hZ a v‖ ≤ C * ‖X v - Z v‖ := by
  refine ⟨overlapAppliedBound a, overlapAppliedBound_nonneg a, ?_⟩
  intro H X Z hX hZ v
  let Q := goodOverlap X Z hX hZ a
  let L := fittedPartial X Z hX hZ a
  let B := (overlapResolution X Z hX hZ).bounded (overlapInverseRoot a)
  let C := overlapMultiplierBound a
  have hC : 0 ≤ C := overlapMultiplierBound_nonneg a
  have hQ := goodOverlap_projection X Z hX hZ a
  have hXQ := fittedOverlap_source X Z hX hZ ha.1
  have hQX : Q * X = Q := by
    simpa only [star_mul, hX.1.star_eq, hQ.1.star_eq] using congrArg star hXQ
  have hLQ : L * Q = L := (fittedPartial_spaces X Z hX hZ ha.1).1
  have hLX : L * X = L := by calc
    _ = (L * Q) * X := by rw [hLQ]
    _ = _ := by rw [mul_assoc, hQX, hLQ]
  let u := X v
  have hd := fittedOverlap_uniform_defects X Z hX hZ ha u
  have hXu : X u = u := DFunLike.congr_fun hX.2 v
  have hQv : Q u = Q v := DFunLike.congr_fun hQX v
  have hLv : L u = L v := DFunLike.congr_fun hLX v
  have hZv : Z (Z v) = Z v := DFunLike.congr_fun hZ.2 v
  have hnX (w : H.E) : ‖X w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using X.le_of_opNorm_le (show IsStarProjection X from ⟨hX.2, hX.1⟩).norm_le w
  have hnZ (w : H.E) : ‖Z w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using Z.le_of_opNorm_le (show IsStarProjection Z from ⟨hZ.2, hZ.1⟩).norm_le w
  have hT : ‖u - (X * Z * X) u‖ ≤ ‖u - Z u‖ := by
    change ‖u - X (Z (X u))‖ ≤ _
    calc
      _ = ‖X (u - Z u)‖ := by simp only [map_sub, hXu]
      _ ≤ _ := hnX _
  have huv : ‖u - Z u‖ ≤ 2 * ‖u - Z v‖ := by
    calc
      _ = ‖(u - Z v) - Z (u - Z v)‖ := by rw [map_sub, hZv]; congr 1; abel
      _ ≤ ‖u - Z v‖ + ‖Z (u - Z v)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hnZ (u - Z v)]
  have hLu : ‖L u - Z u‖ ≤ ‖B u - u‖ := by
    change ‖Z (X (B u)) - Z u‖ ≤ _
    calc
      _ = ‖Z (X (B u - u))‖ := by simp only [map_sub, hXu]
      _ ≤ _ := (hnZ _).trans (hnX _)
  have hd₁ : ‖Q u - u‖ ≤ C * ‖u - Z u‖ :=
    hd.1.trans (mul_le_mul_of_nonneg_left hT hC)
  have hd₂ : ‖B u - u‖ ≤ C * ‖u - Z u‖ :=
    hd.2.trans (mul_le_mul_of_nonneg_left hT hC)
  change ‖u - Q v‖ ≤ 2 * (1 + C) * ‖u - Z v‖ ∧ ‖u - L v‖ ≤ 2 * (1 + C) * ‖u - Z v‖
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

private theorem partial_contraction {H : Hilbert} {L X : Op H} (hX : IsStarProjection X)
    (hI : L.adjoint * L = X) (v : H.E) : ‖L v‖ ≤ ‖v‖ := by
  have hb : ‖L‖ * ‖L‖ ≤ 1 := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self]
    change ‖L.adjoint * L‖ ≤ 1
    rw [hI]
    exact hX.norm_le
  simpa only [one_mul] using L.le_of_opNorm_le (show ‖L‖ ≤ 1 by nlinarith [norm_nonneg L]) v

set_option maxHeartbeats 1800000 in
/-- A splice that retains the overlap polar has a uniform adjoint error,
with only the applied trial-minus-target and reserve norms on the right. -/
theorem fittedFibreSplice_adjoint_error {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (0 : ℝ), ∀ (X Z R Q B L : Op internalFibreHilbert),
      FourReserveCellPolar X Z R Q B a →
      L.adjoint * L = X → L * L.adjoint = Z → L * Q = B →
      ∀ v, ‖(L.adjoint - Z) v‖ ≤ C * (‖(X - Z) v‖ + ‖R v‖) := by
  obtain ⟨D, hD, hBounds⟩ := fittedPartial_uniform_applied_defects ha
  refine ⟨2 * D + 2, by linarith, ?_⟩
  intro X Z R Q B L hP hI hF hL v
  have hInv : (L.adjoint).adjoint * L.adjoint = Z := by
    rwa [ContinuousLinearMap.adjoint_adjoint]
  have hA (v : InternalFibre) : ‖L.adjoint v‖ ≤ ‖v‖ :=
    partial_contraction hP.freeProjection hInv v
  have hB (v : InternalFibre) : ‖L v‖ ≤ ‖v‖ := partial_contraction hP.trialProjection hI v
  have hE : (X - R) - (Z - R) = X - Z := by abel
  have hDiff : (X - R) v - (Z - R) v = (X - Z) v := by rw [← sub_apply, hE]
  have hb := hBounds _ _ (reserveExcludedProjection hP.trialProjection hP.reserveProjection hP.trialReserve)
    (reserveExcludedProjection hP.freeProjection hP.reserveProjection hP.freeReserve) v
  rw [← hP.retained, ← hP.polar, hDiff] at hb
  have hErr : L - Z = L * (X - Q) + (B - Z) := by
    rw [mul_sub, partial_mul_initial hP.trialProjection hI, hL]
    abel
  have hAdj : L.adjoint - Z = L.adjoint * (Z - L) + (X - Z) := by
    rw [mul_sub, partial_mul_initial hP.freeProjection hInv, hI]
    abel
  have hR : (X - Q) v = ((X - R) v - Q v) + R v := by simp only [sub_apply]; abel
  have hF' : (B - Z) v = ((X - Z) v - R v) - ((X - R) v - B v) := by simp only [sub_apply]; abel
  have hI' : ‖(L - Z) v‖ ≤ (2 * D + 1) * ‖(X - Z) v‖ + 2 * ‖R v‖ := calc
    _ = ‖L ((X - Q) v) + (B - Z) v‖ := by rw [hErr]; rfl
    _ ≤ ‖L ((X - Q) v)‖ + ‖(B - Z) v‖ := norm_add_le _ _
    _ ≤ (‖((X - R) v - Q v)‖ + ‖R v‖) +
      (‖(X - Z) v‖ + ‖R v‖ + ‖((X - R) v - B v)‖) := by
        apply add_le_add ((hB _).trans (hR.symm ▸ norm_add_le _ _))
        rw [hF']
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ _ := by linarith [hb.1, hb.2]
  calc
    _ = ‖L.adjoint ((Z - L) v) + (X - Z) v‖ := by rw [hAdj]; rfl
    _ ≤ ‖L.adjoint ((Z - L) v)‖ + ‖(X - Z) v‖ := norm_add_le _ _
    _ ≤ ‖(L - Z) v‖ + ‖(X - Z) v‖ := by
      apply add_le_add_left
      refine (hA ((Z - L) v)).trans_eq ?_
      exact norm_sub_rev (Z v) (L v)
    _ ≤ _ := by
      calc
        _ ≤ ((2 * D + 1) * ‖(X - Z) v‖ + 2 * ‖R v‖) + ‖(X - Z) v‖ :=
          add_le_add_left hI' _
        _ = (2 * D + 2) * ‖(X - Z) v‖ + 2 * ‖R v‖ := by ring
        _ ≤ _ := by
          rw [mul_add]
          apply add_le_add_right
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem unitaryTransport_adjoint {H : Hilbert} (J : H.E ≃ₗᵢ[ℂ] H.E) (A B : Op H)
    (h : ∀ v, B (J v) = J (A v)) (v : H.E) : B.adjoint (J v) = J (A.adjoint v) := by
  apply ext_inner_left ℂ
  intro u
  obtain ⟨w, rfl⟩ := J.surjective u
  rw [B.adjoint_inner_right, h, J.inner_map_map, J.inner_map_map, A.adjoint_inner_right]

set_option maxHeartbeats 1800000 in
/-- The same applied bound holds for all four fields conjugated by
the physical rotation from the standard axial frame. -/
theorem physicalDirectionLift_adjoint_error {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (0 : ℝ), ∀ (X Z R Q B L : Space3 → Op internalFibreHilbert) (P : Space3),
      FourReserveCellPolar (X P) (Z P) (R P) (Q P) (B P) a →
      (L P).adjoint * L P = X P → L P * (L P).adjoint = Z P → L P * Q P = B P →
      ∀ v, ‖((physicalDirectionLift L P).adjoint - physicalDirectionLift Z P) v‖ ≤
        C * (‖(physicalDirectionLift X P - physicalDirectionLift Z P) v‖ +
          ‖physicalDirectionLift R P v‖) := by
  obtain ⟨C, hC, h⟩ := fittedFibreSplice_adjoint_error ha
  refine ⟨C, hC, fun X Z R Q B L P hP hI hF hQ v => ?_⟩
  obtain ⟨u, rfl⟩ := (physicalDirectionRotation P).surjective v
  rw [sub_apply, sub_apply, unitaryTransport_adjoint (H := internalFibreHilbert)
    (physicalDirectionRotation P) (L P) (physicalDirectionLift L P)
    (physicalDirectionLift_apply L P) u, physicalDirectionLift_apply, physicalDirectionLift_apply,
    physicalDirectionLift_apply, ← map_sub, ← map_sub,
    (physicalDirectionRotation P).norm_map, (physicalDirectionRotation P).norm_map,
    (physicalDirectionRotation P).norm_map, ← sub_apply, ← sub_apply]
  exact h (X P) (Z P) (R P) (Q P) (B P) (L P) hP hI hF hQ u

end QG.Scalar.Scattering
