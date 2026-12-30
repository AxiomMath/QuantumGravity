import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalBudget

/-! The norm lost in the native two-wave merge is the failure mass of
its adjoint read. An occupied one-body rejection bounds that mass
on the entire input, including all correlated count sectors. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000

open QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Witness QG.Scalar.Microscopic
open QG.Scalar.Binding.PressureHardExterior
open scoped ENNReal ComplexOrder InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinAdmission

open ClockJoinOneParticle ClockJoinCoherentCoordinates ClockJoinOpticalRejection
open ClockJoinOpticalBudget ClockJoinCountWindow

open private old new embedOld cross_square_diag crossSquare keep_compl_inner tensorGenerator_mono
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private sumRight from QG.Scalar.BlackHoles.Records.Memory.Alignment
open private square square_diag diag_mono diag_smul tensor_square
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison
open private of_diag_le from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinHalfThreshold
open private rejection_nonneg from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinReachedBudget
open private projection_sq_eq from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorCapture
open private physicalOutputCoordinates from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentCoordinates
open private opticalRejection_le_margin from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalBudget

private theorem re_inner_self {H : Hilbert} (u : H.E) :
    (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

private def keepWaves {H : Hilbert} (P : Op H) : Op (WaveInputs H) :=
  embedOld.toContinuousLinearMap.comp (P.comp old) +
    (sumRight H H).toContinuousLinearMap.comp ((1 - P).comp new)

private theorem keepWaves_apply {H : Hilbert} (P : Op H) (u : (WaveInputs H).E) :
    keepWaves P u = WithLp.toLp 2 (P (old u), (1 - P) (new u)) := by
  change WithLp.toLp 2 (P (old u), 0) + WithLp.toLp 2 (0, (1 - P) (new u)) = _
  simp only [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem square_merge {H : Hilbert} {P : Op H} (hP : IsStarProjection P) :
    square (mergeOp P) = 1 - rejection P := by
  have hSquare := IsSelfAdjoint.star_mul_self (mergeOp P)
  have hOne : IsSelfAdjoint (1 : Op (WaveInputs H)) := star_one _
  have hComplement := hOne.sub
    (IsSelfAdjoint.of_nonneg (rejection_nonneg P))
  have hDiag (u : (WaveInputs H).E) :
      (⟪u, square (mergeOp P) u⟫_ℂ).re = (⟪u, (1 - rejection P) u⟫_ℂ).re := by
    rw [square_diag, sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
      re_inner_self u, WithLp.prod_norm_sq_eq_of_L2 u]
    simp only [rejection, add_apply, inner_add_right, Complex.add_re]
    rw [cross_square_diag (H := WaveInputs H) (K := H) ((1 - P).comp old) u,
      cross_square_diag (H := WaveInputs H) (K := H) (P.comp new) u]
    change ‖embedOld (P (old u) + (1 - P) (new u))‖ ^ 2 =
      ‖old u‖ ^ 2 + ‖new u‖ ^ 2 - (‖(1 - P) (old u)‖ ^ 2 + ‖P (new u)‖ ^ 2)
    rw [LinearIsometry.norm_map, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      _ _ (keep_compl_inner hP _ _), ← pow_two, ← pow_two]
    have hSplit (v : H.E) :
        ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2 := by
      calc
        ‖v‖ ^ 2 = ‖P v + (1 - P) v‖ ^ 2 := by simp [sub_apply]
        _ = _ := by
          rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
            _ _ (keep_compl_inner hP _ _), ← pow_two, ← pow_two]
    linarith only [hSplit (old u), hSplit (new u)]
  exact le_antisymm (of_diag_le hSquare hComplement fun u => (hDiag u).le)
    (of_diag_le hComplement hSquare fun u => (hDiag u).ge)

private theorem square_merge_eq_keep {H : Hilbert} {P : Op H} (hP : IsStarProjection P) :
    square (mergeOp P) = keepWaves P := by
  let A := mergeOp P
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [square, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp, A.adjoint_inner_right,
    keepWaves_apply, WithLp.prod_inner_apply]
  change ⟪embedOld (P (old u) + (1 - P) (new u)),
      embedOld (P (old v) + (1 - P) (new v))⟫_ℂ =
      ⟪old u, P (old v)⟫_ℂ + ⟪new u, (1 - P) (new v)⟫_ℂ
  have hCross (y z : H.E) : ⟪(1 - P) y, P z⟫_ℂ = 0 := by
    rw [← inner_conj_symm, keep_compl_inner hP, map_zero]
  rw [LinearIsometry.inner_map_map, inner_add_left, inner_add_right, inner_add_right,
    keep_compl_inner hP, hCross, zero_add, add_zero]
  have hProj {D : Op H} (hD : IsStarProjection D) (u v : H.E) :
      ⟪D u, D v⟫_ℂ = ⟪u, D v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hD.isSelfAdjoint.adjoint_eq,
      ← mul_apply_eq_comp, hD.isIdempotentElem.eq]
  rw [hProj hP, hProj hP.one_sub]

private theorem square_merge_project {H : Hilbert} {P : Op H} (hP : IsStarProjection P) :
    IsStarProjection (square (mergeOp P)) := by
  refine ⟨?_, IsSelfAdjoint.star_mul_self _⟩
  rw [square_merge_eq_keep hP]
  ext v : 1
  rw [mul_apply_eq_comp, keepWaves_apply P (keepWaves P v), keepWaves_apply P v]
  change WithLp.toLp 2 (P (P (old v)), (1 - P) ((1 - P) (new v))) = _
  rw [← mul_apply_eq_comp, hP.isIdempotentElem.eq,
    ← mul_apply_eq_comp, hP.one_sub.isIdempotentElem.eq]

private theorem square_tensorPower {H : Hilbert} (T : TensorModel H) (A : Op H) (n : ℕ) :
    square (tensorPower T A n) = tensorPower T (square A) n := by
  induction n with
  | zero => simp [square, tensorPower]
  | succ n ih => rw [tensorPower, tensor_square, ih, tensorPower]

variable {c : Constants} (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

/-- Every physical count loses at most its summed one-body optical margin. -/
theorem admission_count_deficit_le (b m : ℝ) (hm : 0 ≤ m) (v : (J).total.E) (n : ℕ) :
    ‖physicalInputCoordinates x h s v n‖ ^ 2 -
        ‖physicalOutputCoordinates x ((J).mix b v) n‖ ^ 2 ≤
      2 * opticalMarginIntensity x h s b m v n := by
  let P := openingCut c s b
  let w := physicalInputCoordinates x h s v n
  have hP := openingCut_project c s b
  have hQ := square_merge_project hP
  have hReject := terminalTensor_rejection physicalModel hQ n
  rw [show 1 - square (mergeOp P) = rejection P by rw [square_merge hP, sub_sub_cancel]] at hReject
  have hOrder := (rejection_le_optical c s b).trans
    (smul_le_smul_of_nonneg_left (opticalRejection_le_margin c s (a := b)
      ⟨sub_le_self _ hm, le_add_of_nonneg_right hm⟩) (by norm_num : (0 : ℝ) ≤ 2))
  have hUpper := tensorGenerator_mono physicalModel hOrder n
  rw [tensorGenerator_real_smul] at hUpper
  have hBound := diag_mono (hReject.trans hUpper) w
  rw [← square_tensorPower, sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
    re_inner_self w, square_diag, smul_apply, diag_smul] at hBound
  rw [physical_coordinate_merge]
  exact hBound

/-- The native adjoint applied to the merged wave recovers the accepted
part. Its squared failure on the original input is the merge norm deficit. -/
theorem admission_inverse_deficit (b : ℝ) (v : (J).total.E) :
    ‖v - ((J).mix b).adjoint ((J).mix b v)‖ ^ 2 = ‖v‖ ^ 2 - ‖(J).mix b v‖ ^ 2 := by
  let M := (J).mix b
  let P := M.adjoint.comp M
  have hSurj (w : x.H.E) : M (M.adjoint w) = w :=
    physicalWaveCombine_coisometry x h s _ _ _ b w
  have hP : IsStarProjection P := by
    refine ⟨?_, M.isPositive_adjoint_comp_self.isSelfAdjoint⟩
    ext u : 1
    change M.adjoint (M (M.adjoint (M u))) = M.adjoint (M u)
    rw [hSurj]
  change ‖(1 - P) v‖ ^ 2 = _
  rw [projection_sq_eq hP.one_sub, sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
    re_inner_self v]
  change _ - (⟪v, M.adjoint (M v)⟫_ℂ).re = _
  rw [M.adjoint_inner_right, re_inner_self (M v)]

/-- On the literal native count window the full adjoint loss costs the
summed intensities, with no extra count factor. -/
theorem admission_inverse_sq_le (b m : ℝ) (hm : 0 ≤ m) (cap : ℕ) (v : (J).total.E)
    (hv : nativeJointCutoff x h s cap v = v) :
    ‖v - ((J).mix b).adjoint ((J).mix b v)‖ ^ 2 ≤
      2 * ∑ n ∈ Finset.range (cap + 1), opticalMarginIntensity x h s b m v n := by
  rw [admission_inverse_deficit]
  let u := physicalInputCoordinates x h s v
  let w := physicalOutputCoordinates x ((J).mix b v)
  rw [← (physicalInputCoordinates x h s).norm_map v,
    ← (physicalOutputCoordinates x).norm_map ((J).mix b v)]
  have hSum {H : ℕ → Hilbert} (p : lp (fun n => (H n).E) 2) :
      ‖p‖ ^ 2 = ∑' n, ‖p n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) p
  change ‖u‖ ^ 2 - ‖w‖ ^ 2 ≤ _
  rw [hSum u, hSum w]
  have hu (n : ℕ) (hn : n ∉ Finset.range (cap + 1)) : u n = 0 :=
    physicalInputCoordinates_supported x h s cap n
      (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn) v hv
  have hw (n : ℕ) (hn : n ∉ Finset.range (cap + 1)) : w n = 0 := by
    change physicalOutputCoordinates x ((J).mix b v) n = 0
    rw [physical_coordinate_merge, hu n hn, map_zero]
  rw [tsum_eq_sum (fun n hn => by simp [hu n hn]), tsum_eq_sum (fun n hn => by simp [hw n hn]),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => admission_count_deficit_le x h s b m hm v n

end QG.Scalar.Evaporation.ClockJoinAdmission
