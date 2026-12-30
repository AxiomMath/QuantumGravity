import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxNewton

/-! The scalar and longitudinal Riesz factors of the flat auxiliary symbol
on a complex Fourier density. -/

noncomputable section
namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel

def frequencyDot (k : Space3) (v : Axis → ℂ) : ℂ :=
  ∑ j, (k j : ℂ) * v j

def frequencyProjection (k : Space3) (v : Axis → ℂ) (i : Axis) : ℂ :=
  (k i : ℂ) * (frequencyDot k v / (‖k‖ ^ 2 : ℝ))

private theorem frequencyDot_scale (k : Space3) (a : ℂ) (v : Axis → ℂ) :
    frequencyDot k (fun j => a * v j) = a * frequencyDot k v := by
  simp only [frequencyDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem frequencyDot_sub (k : Space3) (u v : Axis → ℂ) :
    frequencyDot k (fun j => u j - v j) = frequencyDot k u - frequencyDot k v := by
  simp only [frequencyDot, mul_sub, Finset.sum_sub_distrib]

private theorem frequencyDot_frequency (k : Space3) :
    frequencyDot k (fun j => (k j : ℂ)) = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
  simp only [frequencyDot, pow_two, Complex.ofReal_mul]

theorem frequencyDot_projection {k : Space3} (hk : k ≠ 0) (v : Axis → ℂ) :
    frequencyDot k (frequencyProjection k v) = frequencyDot k v := by
  have hn : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))
  have he : frequencyProjection k v =
      fun j => (frequencyDot k v / (‖k‖ ^ 2 : ℝ)) * (k j : ℂ) := by
    funext j
    exact mul_comm _ _
  rw [he, frequencyDot_scale, frequencyDot_frequency, div_mul_cancel₀ _ hn]

def vectorSymbol (k : Space3) (v : Axis → ℂ) (i : Axis) : ℂ :=
  (2 * (‖k‖ ^ 2 : ℝ) : ℂ) * (v i + frequencyProjection k v i / 3)

def vectorInverseSymbol (k : Space3) (v : Axis → ℂ) (i : Axis) : ℂ :=
  (v i - frequencyProjection k v i / 4) / (2 * (‖k‖ ^ 2 : ℝ))

theorem vectorSymbol_inverse {k : Space3} (hk : k ≠ 0) (v : Axis → ℂ) :
    vectorSymbol k (vectorInverseSymbol k v) = v := by
  have hn : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))
  let t : ℂ := (2 * (‖k‖ ^ 2 : ℝ))⁻¹
  have he : vectorInverseSymbol k v = fun j => t * (v j - (4 : ℂ)⁻¹ * frequencyProjection k v j) := by
    funext j
    simp only [vectorInverseSymbol, t]
    ring
  have hd : frequencyDot k (vectorInverseSymbol k v) = t * (1 - (4 : ℂ)⁻¹) * frequencyDot k v := by
    rw [he, frequencyDot_scale, frequencyDot_sub, frequencyDot_scale, frequencyDot_projection hk]
    ring
  funext i
  rw [vectorSymbol, frequencyProjection, hd, congrFun he i]
  unfold frequencyProjection
  dsimp only [t]
  field_simp
  ring

theorem frequencyProjection_norm_le (k : Space3) (v : Axis → ℂ) (i : Axis) :
    ‖frequencyProjection k v i‖ ≤ ∑ j, ‖v j‖ := by
  have hn (j : Axis) : ‖k j‖ ≤ ‖k‖ := PiLp.norm_apply_le _ _
  have hd : ‖frequencyDot k v‖ ≤ ‖k‖ * ∑ j, ‖v j‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hn j) (norm_nonneg _)
  by_cases hk : k = 0
  · simpa [hk, frequencyProjection, PiLp.zero_apply] using
      (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (v j))
  have hpos : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk) 2
  rw [frequencyProjection, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hpos.le]
  calc
    _ ≤ ‖k‖ * ((‖k‖ * ∑ j, ‖v j‖) / ‖k‖ ^ 2) := by gcongr; exact hn i
    _ = _ := by field_simp

theorem vectorInverseSymbol_norm_le (k : Space3) (v : Axis → ℂ) (i : Axis) :
    ‖vectorInverseSymbol k v i‖ ≤ (‖k‖ ^ 2)⁻¹ * ∑ j, ‖v j‖ := by
  by_cases hk : k = 0
  · simp [hk, vectorInverseSymbol]
  have hpos : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk) 2
  have hi : ‖v i‖ ≤ ∑ j, ‖v j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)
  have hnum : ‖v i - frequencyProjection k v i / 4‖ ≤ 2 * ∑ j, ‖v j‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hp := frequencyProjection_norm_le k v i
    have hsum : 0 ≤ ∑ j, ‖v j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hi, hp, hsum]
  rw [vectorInverseSymbol, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)

end QG.Scalar.Geometry.AuxiliaryPrice
