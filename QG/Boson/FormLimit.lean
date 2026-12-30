import QG.Boson.Difference
import QG.Boson.PhaseCalculus

/-! The Wick difference is continuous in its deterministic white shift.
On a bounded ray its Gaussian square norm vanishes to order two. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Boson.Shear
open ScalarModel

variable {c : Constants} (a : Shear c) (b : WhiteBasis)

private theorem matrix_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : RealTrilinear E) (d e u v : E) :
    3 * A d u v - 3 * A e u v = 3 * A (d-e) u v := by
  simp only [map_sub, sub_apply, mul_sub]

theorem form_hs (d : realFrameSpace) :
    (∑' ij : ℕ × ℕ, (a.form d).matrix b ij.1 ij.2 ^ 2) ≤
      9 * (contractionCost a.C / 2 ^ a.cut.first) * ‖d‖ ^ 2 := by
  simp only [WickForm.matrix, form_B, mul_pow]
  rw [tsum_mul_left, mul_assoc (9 : ℝ), show (3:ℝ)^2 = 9 by norm_num]
  exact mul_le_mul_of_nonneg_left (a.hs b d).2 (by norm_num)

theorem form_sub_matrix (d e : realFrameSpace) (i j : ℕ) :
    ((a.form d).sub (a.form e)).matrix b i j = (a.form (d-e)).matrix b i j :=
  matrix_sub a.A d e (b i) (b j)

private theorem coeff_tendsto {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : RealTrilinear E) {ι : Type} {l : Filter ι} {p : ι → E} {d : E}
    (hp : Tendsto p l (𝓝 d)) :
    Tendsto (fun i => ‖(3 : ℝ) • A (p i) (p i) - (3 : ℝ) • A d d‖ ^ 2 +
      (A (p i) (p i) (p i) - A d d d)^2) l (𝓝 0) := by
  have hc : Continuous fun u => A u u := A.continuous.clm_apply continuous_id
  have hv := (hc.tendsto d).comp hp
  have hv' := ((hc.clm_apply continuous_id).tendsto d).comp hp
  have ht := ((((hv.const_smul (3:ℝ)).sub_const ((3:ℝ) • A d d)).norm.pow 2).add
    ((hv'.sub_const (A d d d)).pow 2))
  simp only [id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at ht
  exact ht

set_option maxHeartbeats 850000 in
theorem form_tendsto {ι : Type} {l : Filter ι} {p : ι → realFrameSpace} {d : realFrameSpace}
    (hp : Tendsto p l (𝓝 d)) :
    Tendsto (fun i => ((a.form (p i)).sub (a.form d)).moment b) l (𝓝 0) := by
  let C := 9 * (contractionCost a.C / 2 ^ a.cut.first)
  have hs : Tendsto (fun i => ∑' ij : ℕ × ℕ, (a.form (p i - d)).matrix b ij.1 ij.2 ^ 2)
      l (𝓝 0) := by
    have h := ((hp.sub_const d).norm.pow 2).const_mul C
    rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact squeeze_zero (fun _ => tsum_nonneg (fun _ => sq_nonneg _)) (fun i => a.form_hs b _) h
  have h := (hs.const_mul 2).add (coeff_tendsto a.A hp)
  rw [mul_zero, add_zero] at h
  simp only [WickForm.moment, form_sub_matrix, add_assoc]
  exact h

theorem moment_coeff (t : ℝ) (d u v : realFrameSpace) :
    (a.form (t • d)).B u v = t * (a.form d).B u v ∧
    (a.form (t • d)).L = (t ^ 2 : ℝ) • (a.form d).L ∧
    (a.form (t • d)).r = t ^ 3 * (a.form d).r := by
  suffices h : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : RealTrilinear E)
      (d u v : E), 3 * A (t • d) u v = t * (3 * A d u v) ∧
      (3 : ℝ) • A (t • d) (t • d) = t ^ 2 • ((3 : ℝ) • A d d) ∧
      A (t • d) (t • d) (t • d) = t ^ 3 * A d d d from h a.A d u v
  intro E _ _ A d u v
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]; ring
  · ext x
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  · simp only [map_smul, smul_apply, smul_eq_mul]; ring

theorem moment_small {t : ℝ} (ht : |t| ≤ 1) (d : realFrameSpace) :
    (a.form (t • d)).moment b ≤ (a.form d).moment b * t ^ 2 := by
  have h₁ (i j : ℕ) : (a.form (t • d)).matrix b i j = t * (a.form d).matrix b i j :=
    (a.moment_coeff t d (b i) (b j)).1
  obtain ⟨h₂,h₃⟩ := (a.moment_coeff t d d d).2
  have ht' : t ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have he : ‖(a.form (t • d)).L‖ = t^2 * ‖(a.form d).L‖ := by
    rw [h₂]
    have h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) :
        ‖t^2 • L‖ = t^2 * ‖L‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    exact h (a.form d).L
  simp only [WickForm.moment, h₁, mul_pow, tsum_mul_left, he, h₃]
  have h₄ := mul_le_of_le_one_left (sq_nonneg t) ht'
  have h₆ := (mul_le_of_le_one_left (mul_nonneg (sq_nonneg t) (sq_nonneg t)) ht').trans h₄
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg ‖(a.form d).L‖),
    mul_le_mul_of_nonneg_right h₆ (sq_nonneg (a.form d).r)]

end QG.Boson.Shear
