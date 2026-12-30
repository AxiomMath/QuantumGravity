import QG.Scalar.Scattering.DatedPackets.FastTensorTurns

/-! Quantitative parity decomposition of a normalized tensor momentum jet.
Odd components contain one transverse index. Even components differing
from the axial wave contain two, or a longitudinal metric entry. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Scattering.FastTensor
open ScalarModel Boson

open private half quarter wave wave_add wave_rotate wave_bound half_norm half_mixed quarter_even
  from QG.Scalar.Scattering.DatedPackets.FastTensorTurns

private theorem wave_neg (A : MetricMatrix) (f : Axis → ℂ) (t : ℂ) :
    -wave A f t = wave (-A) f t := by
  ext <;> simp [wave]

private theorem wave_error (A B : MetricMatrix) (e o : Axis → ℂ) (t : ℂ) {d : ℝ}
    (hd : 0 ≤ d) (he : ∀ i, ‖e i‖ ≤ 1) (ho : ∀ i, ‖o i‖ ≤ d) :
    ‖wave A (e+o) t + wave B (e-o) t - wave (A+B) e t‖ ≤
      2 * d * ‖A-B‖ + d^2 * ‖A+B‖ := by
  have h₁ (i : Axis) :
      (e i + o i) • A + (e i - o i) • B - e i • (A+B) = o i • (A-B) := by
    module
  have h₂ (i j : Axis) :
      ((e i + o i) * (e j + o j)) • A + ((e i - o i) * (e j - o j)) • B -
        (e i * e j) • (A+B) =
      (e i * o j + o i * e j) • (A-B) + (o i * o j) • (A+B) := by
    module
  have hp (i j : Axis) : ‖e i * o j + o i * e j‖ ≤ 2 * d := by
    rw [two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (he i)).trans (ho j)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (he j)).trans (ho i)
  simp only [wave, Prod.norm_def, Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add, max_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_self, norm_zero]
    positivity
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simp only [Pi.sub_apply, Pi.add_apply, h₁, norm_smul]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right ((ho i).trans (by linarith)) (norm_nonneg _)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simp only [Pi.sub_apply, Pi.add_apply, h₂]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hp i j) (norm_nonneg _)
    · rw [norm_smul, norm_mul, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (ho i) (ho j) (norm_nonneg _) hd) (norm_nonneg _)
  · rw [smul_add, sub_self, norm_zero]
    positivity

private theorem wave_even {A B : MetricMatrix} {e o : Axis → ℂ} (t : ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ i, ‖e i‖ ≤ 1) (ho : ∀ i, ‖o i‖ ≤ δ)
    (hS : ‖A+B‖ ≤ 36) (hD : ‖A-B‖ ≤ 108 * δ) :
    ‖wave A (e+o) t + wave B (e-o) t - wave (A+B) e t‖ ≤ 252 * δ^2 := by
  refine (wave_error A B e o t hδ he ho).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2*δ))
    (mul_le_mul_of_nonneg_left hS (sq_nonneg δ))).trans_eq ?_
  ring

private theorem wave_odd {A B : MetricMatrix} {e o : Axis → ℂ} {t : ℂ}
    {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ i, ‖e i‖ ≤ 1) (ho : ∀ i, ‖o i‖ ≤ min δ 1)
    (ht : ‖t‖ ≤ 1) (hS : ‖A+B‖ ≤ 36) (hD : ‖A-B‖ ≤ 108 * δ) :
    ‖wave A (e+o) t - wave B (e-o) t‖ ≤ 288 * δ := by
  have hd : 0 ≤ min δ 1 := le_min hδ zero_le_one
  have h := wave_error A (-B) e o t hd he ho
  rw [← wave_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  refine (norm_le_norm_sub_add _ (wave (A-B) e t)).trans (add_le_add h
    ((wave_bound he ht).trans hD) |>.trans ?_)
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left δ 1)
    (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg (A+B))
  have hq := mul_le_of_le_one_left (norm_nonneg (A-B))
    (show (min δ 1)^2 ≤ 1 from pow_le_one₀ hd (min_le_right _ _))
  linarith only [hp,hq,hD,mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*δ)]

private def axial (f : Axis → ℂ) (i : Axis) : ℂ := if i = 2 then f i else 0

private theorem wave_half (A : MetricMatrix) (f : Axis → ℂ) (t : ℂ) :
    half.jet (wave A f t) = wave (half.mat A) (axial f - (f - axial f)) t := by
  apply wave_rotate
  intro i
  fin_cases i <;> norm_num [half, axial, Fin.sum_univ_three]

private theorem wave_quarter (A : MetricMatrix) (f : Axis → ℂ) (t : ℂ) :
    quarter.jet (wave A (axial f) t) = wave (quarter.mat A) (axial f) t := by
  apply wave_rotate
  intro i
  fin_cases i <;> norm_num [quarter, axial, Fin.sum_univ_three]

private theorem wave_central {A : MetricMatrix} {f : Axis → ℂ} {t : ℂ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (ht : ‖t‖ ≤ 1) (hs : Aᵀ = A) (htr : A.trace = 0) :
    let m := wave (A + half.mat A) (axial f) t
    ‖m + quarter.jet m‖ ≤ 4 * ‖A 2 2‖ := by
  dsimp only
  rw [wave_quarter, wave_add]
  apply (wave_bound _ ht).trans (quarter_even A hs htr)
  intro i
  unfold axial
  split_ifs
  · exact hf i
  · simp

end QG.Scalar.Scattering.FastTensor
