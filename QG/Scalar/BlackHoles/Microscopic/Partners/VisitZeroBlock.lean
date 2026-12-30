import QG.Scalar.BlackHoles.Microscopic.Residence.ContactPhases
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! The norm loss of the actual reciprocal vacuum block and a finite
observability criterion for strict escape. -/

noncomputable section

open Filter Matrix WithLp
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The same right mixer appears transposed on the vacuum row. -/
def contactZeroBlock (c : ι → ℝ) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Uᵀ * Matrix.diagonal (fun i => (c i : ℂ)) * U

/-- A strict-loss coordinate sees every eigenvector of the unitary
`U * Uᵀ` governing the successive uses of one mixer. -/
def observesEigenvectors (V : Matrix ι ι ℂ) (a : ι) : Prop :=
  ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → V *ᵥ v = z • v → v a ≠ 0

private theorem unitary_mulVec_norm {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (x : ι → ℂ) : ‖toLp 2 (V *ᵥ x)‖ = ‖toLp 2 x‖ := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  let A := T V
  have hA : A.adjoint.comp A = 1 := by
    change A.adjoint * A = 1
    rw [show A.adjoint = T (star V) from (map_star T V).symm, ← map_mul,
      Matrix.mem_unitaryGroup_iff'.mp hV, map_one]
  have hi := A.isometry_iff_adjoint_comp_self.mpr hA
  change ‖A (toLp 2 x)‖ = ‖toLp 2 x‖
  simpa only [map_zero, dist_zero_right] using hi.dist_eq (toLp 2 x) 0

private theorem diagonal_norm_sq_defect (c : ι → ℝ) (y : ι → ℂ) :
    ‖toLp 2 y‖ ^ 2 - ‖toLp 2 (Matrix.diagonal (fun i => (c i : ℂ)) *ᵥ y)‖ ^ 2 =
      ∑ i, (1 - c i ^ 2) * ‖y i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- If one lossy coordinate sees all eigenvectors, the unmixed
contraction and its returning phase have no undamped eigenmode. -/
theorem contactZeroBlock_spectrum_lt (c : ι → ℝ) (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (h₀ : ∀ i, 0 ≤ c i) (h₁ : ∀ i, c i ≤ 1) {a : ι} (ha : c a < 1)
    (hobs : observesEigenvectors (U * Uᵀ) a) :
    ∀ z ∈ spectrum ℂ (contactZeroBlock c U), ‖z‖ < 1 := by
  intro z hz
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (c i : ℂ))
  let V := U * Uᵀ
  have hUt := Matrix.transpose_mem_unitaryGroup_iff.mpr hU
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := mul_mem hU hUt
  have hsp : z ∈ spectrum ℂ (contactZeroBlock c U).toLin' :=
    by simpa only [Matrix.spectrum_toLin'] using hz
  obtain ⟨x, hx, hx₀⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hsp).exists_hasEigenvector
  have hxe : contactZeroBlock c U *ᵥ x = z • x := by
    exact Module.End.mem_eigenspace_iff.mp hx
  let y := U *ᵥ x
  have hy₀ : y ≠ 0 := by
    intro hy
    have hh : Uᴴ *ᵥ y = x := by
      rw [show y = U *ᵥ x from rfl, mulVec_mulVec, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, one_mulVec]
    rw [hy, mulVec_zero] at hh
    exact hx₀ hh.symm
  have hy : V *ᵥ (D *ᵥ y) = z • y := by
    change (U * Uᵀ) *ᵥ (D *ᵥ (U *ᵥ x)) = _
    simp only [mulVec_mulVec]
    rw [show (U * Uᵀ) * (D * U) = U * contactZeroBlock c U by simp [contactZeroBlock, D, mul_assoc]]
    rw [← mulVec_mulVec, hxe, mulVec_smul]
  have hnorm : ‖toLp 2 (D *ᵥ y)‖ = ‖z‖ * ‖toLp 2 y‖ := by
    rw [← unitary_mulVec_norm hV (D *ᵥ y), hy]
    exact norm_smul z (toLp 2 y)
  have hp : 0 < ‖toLp 2 y‖ := norm_pos_iff.mpr (fun h => hy₀ (by
    have h' := congrArg WithLp.ofLp h
    exact h'))
  have hd := diagonal_norm_sq_defect c y
  change ‖toLp 2 y‖ ^ 2 - ‖toLp 2 (D *ᵥ y)‖ ^ 2 = _ at hd
  have hnn (i : ι) : 0 ≤ (1 - c i ^ 2) * ‖y i‖ ^ 2 := mul_nonneg
    (sub_nonneg.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (h₁ i)) (h₀ i)])) (sq_nonneg _)
  have hle : ‖toLp 2 (D *ᵥ y)‖ ≤ ‖toLp 2 y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hnn i)]
  by_contra! h
  have hz₁ : ‖z‖ = 1 := by rw [hnorm] at hle; nlinarith [mul_nonneg (sub_nonneg.mpr h) hp.le]
  rw [hnorm, hz₁, one_mul, sub_self] at hd
  have hprod (i : ι) : (1 - c i ^ 2) * ‖y i‖ ^ 2 = 0 := by
    have hi := Finset.single_le_sum (f := fun j => (1 - c j ^ 2) * ‖y j‖ ^ 2)
      (fun j _ => hnn j) (Finset.mem_univ i)
    exact le_antisymm (hd ▸ hi) (hnn i)
  have hya : y a = 0 := by
    have hpos : 0 < 1 - c a ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < 1 + c a by linarith [h₀ a])]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hprod a)).resolve_left hpos.ne'))
  have hDy : D *ᵥ y = y := by
    ext i
    rw [mulVec_diagonal]
    by_cases hc : c i = 1
    · simp [hc]
    · have hlt : c i < 1 := lt_of_le_of_ne (h₁ i) hc
      have hpos : 0 < 1 - c i ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + c i by linarith [h₀ i])]
      have hi : y i = 0 := norm_eq_zero.mp
        (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hprod i)).resolve_left hpos.ne'))
      simp [hi]
  rw [hDy] at hy
  exact hobs z y hy₀ hy hya

/-- Finite matrices with strictly subunit spectrum have exponentially
decaying powers in the Euclidean operator norm. -/
theorem visitMatrix_power_decay [Nonempty ι] (M : Matrix ι ι ℂ)
    (h : ∀ z ∈ spectrum ℂ M, ‖z‖ < 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, ‖M ^ n‖ ≤ r ^ n := by
  have hsp : spectralRadius ℂ M < 1 :=
    spectrum.spectralRadius_lt_of_forall_lt (r := 1) M h
  have hsp₀ : spectralRadius ℂ M ≠ ⊤ := (hsp.trans ENNReal.one_lt_top).ne
  have hlt : (spectralRadius ℂ M).toReal < 1 :=
    (ENNReal.toReal_lt_toReal hsp₀ ENNReal.one_ne_top).mpr hsp
  obtain ⟨r, hsr, hr⟩ := exists_between hlt
  have hr₀ : 0 < r := ENNReal.toReal_nonneg.trans_lt hsr
  refine ⟨r, ⟨hr₀, hr⟩, ?_⟩
  have h := ((ENNReal.continuousAt_toReal hsp₀).tendsto.comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M)).eventually (gt_mem_nhds hsr)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hen : ‖M ^ n‖ ^ (1 / (n : ℝ)) < r := by
    change (ENNReal.ofReal (‖M ^ n‖ ^ (1 / (n : ℝ)))).toReal < r at hn
    rw [ENNReal.toReal_ofReal (by positivity)] at hn
    exact hn
  have hc : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₁
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ ‖M ^ n‖ ^ (1 / (n : ℝ))) hen.le hc.le
  rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hc.ne', Real.rpow_one, Real.rpow_natCast] at he
  exact he

/-- Exponential decay of the same vacuum block, for any fixed level
whose mixer satisfies the eigenvector test. The norm is the Euclidean
operator norm. -/
theorem contactZeroBlock_power_decay (c : ι → ℝ) (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (h₀ : ∀ i, 0 ≤ c i) (h₁ : ∀ i, c i ≤ 1) {a : ι} (ha : c a < 1)
    (hobs : observesEigenvectors (U * Uᵀ) a) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, ‖contactZeroBlock c U ^ n‖ ≤ r ^ n := by
  let : Nonempty ι := ⟨a⟩
  exact visitMatrix_power_decay _ (contactZeroBlock_spectrum_lt c U hU h₀ h₁ ha hobs)

end QG.Scalar.Microscopic
