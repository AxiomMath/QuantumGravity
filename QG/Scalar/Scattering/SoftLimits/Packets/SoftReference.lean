import QG.Scalar.Scattering.SoftLimits.Packets.SoftTensor
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoost
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable

/-! Pointwise norm estimates on the reference marked kernel with its original cutoffs. -/

noncomputable section
open scoped InnerProductSpace Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

theorem norm_softSum_le (c : Constants) (P : Four) (hP : ‖P.2‖ < P.1)
    (n l : Space3) (hn : ‖n‖ ≤ 1) (hl : ‖l‖ = 1) :
    ‖softSum c P n l‖ ≤ c.vertex * P.1 := by
  let p (i : Fin 2) := boostTo P (nullVec (opposite (invariantMass P) n i))
  have hv := (vertex_pos c).le
  have hp (i : Fin 2) : (p i).1 = ‖(p i).2‖ := boostTo_null_energy P hP _
  calc
    ‖softSum c P n l‖ = (c.vertex / 2) * ‖∑ i, Tsoft (p i) l‖ := by
      simp only [softSum, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c.vertex / 2), p]
    _ ≤ (c.vertex / 2) * ∑ i, 2 * (p i).1 := by
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => norm_Tsoft_le (p i) (hp i) l hl)) (by positivity)
    _ = c.vertex * P.1 * ‖n‖ := by
      rw [← Finset.mul_sum, show (∑ i, (p i).1) = P.1 * ‖n‖ from boostTo_opposite_energy P hP n]
      ring
    _ ≤ c.vertex * P.1 := mul_le_of_le_one_right (mul_nonneg hv ((norm_nonneg _).trans hP.le)) hn

private theorem abs_entry_le_frobenius (M : Mat3) (i j : Axis) : |M i j| ≤ ‖M‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]
  calc
    (M i j)^2 = ‖M i j‖ ^ 2 := (sq_abs _).symm
    _ ≤ ∑ b, ‖M i b‖ ^ 2 := Finset.single_le_sum (fun b _ => sq_nonneg ‖M i b‖)
      (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ b, ‖M a b‖ ^ 2 := Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖M a b‖) (Finset.mem_univ i)

theorem reference_angular_factor_le (A : CollisionData) (g b : ℝ) (ell : ℝ)
    (hell : 1 ≤ ell) :
    let d := ((1 - b) / 2) * (1 - (1 - b) / 2)
    |A.χ ((1 - b ^ 2) * ell) * (g ^ 2 / 8 * (d⁻¹ - 2 + d))| ≤ g ^ 2 * ell / 2 := by
  intro d
  have he := zero_lt_one.trans_le hell
  have hχ := step_bounds A ((1 - b ^ 2) * ell)
  by_cases h : (1 - b ^ 2) * ell ≤ 1
  · rw [A.step.2.1 _ h, zero_mul, abs_zero]
    positivity
  have hfull : 1 < (1 - b ^ 2) * ell := lt_of_not_ge h
  have hid : 1 - b ^ 2 = 4 * d := by dsimp [d]; ring
  rw [hid] at hfull
  have hd : 0 < d := by
    by_contra! hd
    have hn := mul_nonpos_of_nonpos_of_nonneg hd he.le
    linarith
  have hd₁ : d ≤ 1 / 4 := by dsimp [d]; nlinarith [sq_nonneg b]
  have hi : d⁻¹ ≤ 4 * ell := by
    rw [← one_div, div_le_iff₀ hd]
    nlinarith only [hfull]
  have heq : d⁻¹ - 2 + d = (1 - d)^2 / d := by
    field_simp
    ring
  have hnon : 0 ≤ d⁻¹ - 2 + d := by rw [heq]; positivity
  have hle : d⁻¹ - 2 + d ≤ 4 * ell := by linarith
  rw [abs_of_nonneg (mul_nonneg hχ.1 (mul_nonneg (by positivity) hnon))]
  calc
    _ ≤ 1 * (g ^ 2 / 8 * (d⁻¹ - 2 + d)) :=
      mul_le_mul_of_nonneg_right hχ.2 (by positivity)
    _ ≤ 1 * (g ^ 2 / 8 * (4 * ell)) := by gcongr
    _ = _ := by ring

/-- On every future timelike pair and nonzero marked momentum the reference
kernel has just one inverse soft energy, with uniform angular cutoffs. -/
theorem abs_originalMark_le (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (i j : Axis) (hP : ‖(total p).2‖ < (total p).1) (hq : q a ≠ 0) :
    let m := invariantMass (total p)
    let t := m / c.mass
    let ρ := -minkowski (total p) (nullVec (q a)) / m ^ 2
    |originalMark A c p q a i j| ≤
      |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
        (2 * c.vertex * (total p).1) / ‖q a‖ * |A.ratio t ρ| / Real.sqrt 3 := by
  let P := total p
  intro m t ρ
  let l := unitDirection (q a)
  let n := unitDirection (rest P (nullVec (p 0))).2
  let B := rest P (P - nullVec (q a))
  let n' := unitDirection (rest B (rest P (nullVec (q (a+1))))).2
  let b := ⟪n, n'⟫_ℝ
  let d := ((1-b)/2) * (1 - (1-b)/2)
  let ell := 1 + |Real.log t|
  let diff := softSum c P n l - softSum c P n' l
  have hl : ‖l‖ = 1 := by
    rw [show l = ‖q a‖⁻¹ • q a from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
  have hn : ‖n‖ ≤ 1 := norm_unitDirection_le_one _
  have hn' : ‖n'‖ ≤ 1 := norm_unitDirection_le_one _
  have hd : |diff i j| ≤ 2 * c.vertex * P.1 := calc
    _ ≤ ‖diff‖ := abs_entry_le_frobenius diff i j
    _ ≤ ‖softSum c P n l‖ + ‖softSum c P n' l‖ := norm_sub_le _ _
    _ ≤ c.vertex * P.1 + c.vertex * P.1 :=
      add_le_add (norm_softSum_le c P hP n l hn hl) (norm_softSum_le c P hP n' l hn' hl)
    _ = _ := by ring
  have hangular := reference_angular_factor_le A (c.vertex * m) b ell
    (le_add_of_nonneg_right (abs_nonneg (Real.log t)))
  change |A.ceiling t * A.χ ((1 - b^2) * ell) *
    ((c.vertex * m)^2 / 8 * (d⁻¹ - 2 + d)) * diff i j /
      ‖q a‖ * A.ratio t ρ / Real.sqrt 3| ≤ _
  rw [mul_assoc (A.ceiling t), abs_div, abs_mul, abs_div, abs_mul,
    abs_mul (A.ceiling t), abs_of_nonneg (norm_nonneg (q a)), abs_of_nonneg (Real.sqrt_nonneg 3)]
  dsimp only at hangular
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hangular (abs_nonneg _)) hd
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity))) (norm_nonneg _))
      (abs_nonneg _)) (Real.sqrt_nonneg _)

end QG.Scalar.Scattering
