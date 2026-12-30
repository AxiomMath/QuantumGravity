import QG.Scalar.Scattering.DatedPackets.FittedCubicJetRotation

/-! Two spatial rotations fixing the last axis. For a symmetric traceless
matrix the quarter-turn negates its planar traceless part. The only
error in the even part is a multiple of the longitudinal entry. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Scattering.FastTensor
open ScalarModel Boson

private def half : CubicRotation where
  R := !![-1,0,0; 0,-1,0; 0,0,1]
  ortho := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

private def quarter : CubicRotation where
  R := !![0,-1,0; 1,0,0; 0,0,1]
  ortho := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

/-- Normalized momentum jet, with the frequency multiplier left free. -/
private def wave (A : MetricMatrix) (f : Axis → ℂ) (t : ℂ) : CubicJet :=
  (A, fun i => f i • A, fun i j => (f i * f j) • A, t • A)

private theorem wave_add (A B : MetricMatrix) (f : Axis → ℂ) (t : ℂ) :
    wave A f t + wave B f t = wave (A+B) f t := by
  ext <;> simp [wave]

private theorem wave_rotate (T : CubicRotation) (A : MetricMatrix)
    (f g : Axis → ℂ) (t : ℂ) (h : ∀ i, ∑ j, T.R i j * f j = g i) :
    T.jet (wave A f t) = wave (T.mat A) g t := by
  have h₁ : T.first (fun j => f j • A) = fun i => g i • T.mat A := by
    funext i
    rw [CubicRotation.first_apply]
    simp only [CubicRotation.mat_smul, smul_smul, ← Finset.sum_smul, h]
  have h₂ : T.second (fun i j => (f i * f j) • A) =
      fun i j => (g i * g j) • T.mat A := by
    funext i
    rw [CubicRotation.second_apply]
    have he (a : Axis) : (fun j => (f a * f j) • A) = f a • (fun j => f j • A) := by
      funext j
      rw [Pi.smul_apply, smul_smul]
    simp_rw [he, map_smul, h₁, smul_smul, ← Finset.sum_smul, h]
    funext j
    rw [Pi.smul_apply, smul_smul]
  simp only [wave, CubicRotation.jet, LinearMap.coe_mk, AddHom.coe_mk, h₁, h₂,
    CubicRotation.mat_smul]

private theorem wave_bound {A : MetricMatrix} {f : Axis → ℂ} {t : ℂ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (ht : ‖t‖ ≤ 1) : ‖wave A f t‖ ≤ ‖A‖ := by
  simp only [wave, Prod.norm_def, max_le_iff]
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    rw [norm_smul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans (hf j))
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht

private theorem half_entries (A : MetricMatrix) (i j : Axis) :
    half.mat A i j = (if i = 2 then (1 : ℂ) else -1) *
      (if j = 2 then 1 else -1) * A i j := by
  simp only [CubicRotation.mat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [half]

private theorem half_norm (A : MetricMatrix) : ‖half.mat A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro i j
  rw [half_entries, norm_mul, norm_mul]
  split_ifs <;> simpa using (Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i j

private theorem half_mixed {A : MetricMatrix} {δ : ℝ} (hδ : 0 ≤ δ) (hs : Aᵀ = A)
    (hm : ∀ i, ‖A 2 i‖ ≤ 54 * δ) : ‖A - half.mat A‖ ≤ 108 * δ := by
  have hab (a : ℂ) (h : ‖a‖ ≤ 54 * δ) : ‖a+a‖ ≤ 108 * δ :=
    (norm_add_le _ _).trans (by linarith)
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.sub_apply, half_entries]
  have hswap : A i 2 = A 2 i := congrArg (fun M : MetricMatrix => M 2 i) hs
  split_ifs with hi hj hj
  · simp only [one_mul, sub_self, norm_zero]
    positivity
  · simp only [hi, one_mul, neg_one_mul, sub_neg_eq_add]
    exact hab _ (hm j)
  · simp only [hj, mul_one, neg_one_mul, sub_neg_eq_add, hswap]
    exact hab _ (hm i)
  · simp only [neg_mul_neg, one_mul, sub_self, norm_zero]
    positivity

private theorem quarter_even (A : MetricMatrix) (hs : Aᵀ = A) (ht : A.trace = 0) :
    let S := A + half.mat A
    ‖S + quarter.mat S‖ ≤ 4 * ‖A 2 2‖ := by
  intro S
  have hsym : A 1 0 = A 0 1 := congrArg (fun M : MetricMatrix => M 0 1) hs
  have htrace : A 0 0 + A 1 1 = -A 2 2 := by
    rw [Matrix.trace, Fin.sum_univ_three] at ht
    exact eq_neg_of_add_eq_zero_left ht
  have hzero : A 0 0 = -A 2 2 - A 1 1 := eq_sub_of_add_eq htrace
  have he : S + quarter.mat S =
      !![-2*A 2 2, 0, 0; 0, -2*A 2 2, 0; 0, 0, 4*A 2 2] := by
    ext i j
    simp only [S, Matrix.add_apply, CubicRotation.mat, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [quarter, half, hsym, hzero] <;> ring
  rw [he]
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [norm_mul] <;> linarith [norm_nonneg (A 2 2)]

end QG.Scalar.Scattering.FastTensor
