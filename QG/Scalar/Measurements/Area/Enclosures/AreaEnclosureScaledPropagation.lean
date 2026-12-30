import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureDegreeBalance
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePropagation
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRadialScaling

/-! Both continuation bounds on the unscaled radial bands. -/

noncomputable section

open Complex Metric Set

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The fixed-disk comparison in original radial coordinates, on both the
positive observation band and the reflected observation band. -/
theorem areaRadialCauchy_scaled_placements (F : ℂ → E) (hF : Differentiable ℂ F)
    {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hDisk : ∀ z ∈ sphere (0 : ℂ) (576*R), ‖F z‖ ≤ A)
    (n : ℕ) :
    let f := fun t : ℝ => F t
    areaRadialNorm f 0 (2*R) ≤
      2*((144 : ℝ)^(n+1)*areaRadialNorm f R (2*R)+2*(R*A)*(2 : ℝ)⁻¹^n) ∧
    areaRadialNorm f 0 R ≤
      2*((144 : ℝ)^(n+1)*areaRadialNorm f (-(2*R)) (-R)+2*(R*A)*(2 : ℝ)⁻¹^n) := by
  intro f
  let G := fun z : ℂ => (R : ℂ) • F ((R : ℂ)*z)
  have hG : Differentiable ℂ G := by unfold G; fun_prop
  have hGdisk : ∀ z ∈ sphere (0 : ℂ) 576, ‖G z‖ ≤ R*A := by
    intro z hz
    have hn : ‖z‖ = 576 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hz' : (R : ℂ)*z ∈ sphere (0 : ℂ) (576*R) := by
      rw [mem_sphere, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, hn, mul_comm]
    rw [show G z = (R : ℂ) • F ((R : ℂ)*z) from rfl, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (hDisk _ hz') hR.le
  have hNorm {a b : ℝ} (hab : a ≤ b) :
      areaRadialNorm (fun t : ℝ => G t) a b = areaRadialNorm f (R*a) (R*b) := by
    simp only [G, ← Complex.ofReal_mul, Complex.coe_smul]
    exact areaRadialNorm_dilation f hR hab
  have hp := areaRadialCauchy_positivePlacement G hG (mul_nonneg hR.le hA) hGdisk n
  have hn := areaRadialCauchy_negativePlacement G hG (mul_nonneg hR.le hA) hGdisk n
  rw [hNorm (by norm_num : (0 : ℝ) ≤ 2), hNorm (by norm_num : (1 : ℝ) ≤ 2)] at hp
  rw [hNorm (by norm_num : (0 : ℝ) ≤ 1), hNorm (by norm_num : (-2 : ℝ) ≤ -1)] at hn
  simp only [mul_zero, mul_one, mul_neg, mul_comm R 2] at hp hn
  exact ⟨hp, hn⟩

/-- Both weighted Hölder bounds in original radial coordinates. Each source
budget can be the band norm itself or any upper bound up to the scaled circle
bound. The exponent and constant are independent of the value space. -/
theorem areaRadialHolder_scaled_placements (F : ℂ → E) (hF : Differentiable ℂ F)
    {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hDisk : ∀ z ∈ sphere (0 : ℂ) (576*R), ‖F z‖ ≤ A) :
    let f := fun t : ℝ => F t
    (∀ ε : ℝ, areaRadialNorm f R (2*R) ≤ ε → ε ≤ R*A →
      areaRadialNorm f 0 (2*R) ≤
        296*(R*A)^(1-areaRadialPropagationExponent)*ε^areaRadialPropagationExponent) ∧
    (∀ ε : ℝ, areaRadialNorm f (-(2*R)) (-R) ≤ ε → ε ≤ R*A →
      areaRadialNorm f 0 R ≤
        296*(R*A)^(1-areaRadialPropagationExponent)*ε^areaRadialPropagationExponent) := by
  intro f
  have balance {L a b ε : ℝ} (hObs : areaRadialNorm f a b ≤ ε) (hεA : ε ≤ R*A)
      (hL : ∀ n : ℕ, L ≤ 2*((144 : ℝ)^(n+1)*areaRadialNorm f a b+2*(R*A)*(2 : ℝ)⁻¹^n)) :
      L ≤ 296*(R*A)^(1-areaRadialPropagationExponent)*ε^areaRadialPropagationExponent := by
    refine areaRadial_degreeBalance (mul_pos hR hA)
      ((areaRadialNorm_nonneg f a b).trans hObs) hεA (fun n => (hL n).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hObs (by positivity)) le_rfl) (by norm_num)
  have bounds := areaRadialCauchy_scaled_placements F hF hR hA.le hDisk
  exact ⟨fun _ hObs hεA => balance hObs hεA (fun n => (bounds n).1),
    fun _ hObs hεA => balance hObs hεA (fun n => (bounds n).2)⟩

end QG.Scalar.Laboratory
