import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum

/-! Dense shifted ranges from an invariant symmetric core with a common analytic radius. -/

noncomputable section
open Filter Set
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D : Submodule ℂ H}

private def coefficient (A : D →ₗ[ℂ] D) (x : D) (z : ℂ) (n : ℕ) : H :=
  (z ^ n / (n.factorial : ℂ)) • ((A ^ n) x : H)

private theorem inner_count_powers (A : D →ₗ[ℂ] D)
    (hA : ∀ x y : D, ⟪(A x : H), (y : H)⟫_ℂ = ⟪(x : H), (A y : H)⟫_ℂ)
    (x y : D) (m n : ℕ) :
    ⟪((A ^ m) x : H), ((A ^ n) y : H)⟫_ℂ = ⟪(x : H), ((A ^ (m + n)) y : H)⟫_ℂ := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    calc
      _ = ⟪((A ^ m) x : H), (A ((A ^ n) y) : H)⟫_ℂ := by
        rw [pow_succ', Module.End.mul_apply, hA]
      _ = ⟪(x : H), ((A ^ (m + (n + 1))) y : H)⟫_ℂ := by
        rw [← ih, pow_succ' A n, Module.End.mul_apply]
      _ = _ := by rw [show m + (n + 1) = m + 1 + n by omega]

private theorem antidiagonal_exp_coeff (z w : ℂ) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n,
      (z ^ p.1 / (p.1.factorial : ℂ)) * (w ^ p.2 / (p.2.factorial : ℂ))) =
      (z + w) ^ n / (n.factorial : ℂ) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k =>
    (z ^ j / (j.factorial : ℂ)) * (w ^ k / (k.factorial : ℂ))), add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hjfac : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have h₁ : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h₂ : ((n - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - j)
  have h₃ : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  linear_combination (z ^ j * w ^ (n - j)) * (-hjfac)

private theorem tsum_prod_antidiagonal (F : ℕ × ℕ → ℂ) (hf : Summable F) :
    (∑' p, F p) = ∑' n, ∑ p ∈ Finset.antidiagonal n, F p := by
  let e := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd :
    (Σ n : ℕ, (Finset.antidiagonal n : Finset (ℕ × ℕ))) ≃ ℕ × ℕ)
  rw [← e.tsum_eq F]
  change (∑' p, (F ∘ e) p) = _
  rw [(e.summable_iff.2 hf).tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  congr with n
  rw [tsum_fintype]
  exact Finset.sum_finset_coe _ _

variable [CompleteSpace H]

private theorem norm_analytic_series_eq (A : D →ₗ[ℂ] D)
    (hA : ∀ x y : D, ⟪(A x : H), (y : H)⟫_ℂ = ⟪(x : H), (A y : H)⟫_ℂ)
    (x : D) {z : ℂ} (hz : conj z + z = 0)
    (hs : Summable fun n => ‖coefficient A x z n‖) :
    ‖∑' n, coefficient A x z n‖ = ‖(x : H)‖ := by
  let f := coefficient A x z
  let F (p : ℕ × ℕ) : ℂ := ⟪f p.1, f p.2⟫_ℂ
  have hprod : Summable F := by
    refine ((hs.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
      (fun p => ?_)).of_norm
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using norm_inner_le_norm (𝕜 := ℂ) (f p.1) (f p.2)
  have hinner : ⟪∑' n, f n, ∑' n, f n⟫_ℂ = ∑' p, F p := by
    rw [hprod.tsum_prod' (fun n => (hs.of_norm.hasSum.mapL (innerSL ℂ (f n))).summable)]
    have hleft := hs.of_norm.hasSum.mapL (innerSLFlip ℂ (∑' n, f n))
    simp only [innerSLFlip_apply_apply] at hleft
    rw [← hleft.tsum_eq]
    congr with n
    exact (hs.of_norm.hasSum.mapL (innerSL ℂ (f n))).tsum_eq.symm
  have htotal : (∑' p, F p) = ⟪(x : H), (x : H)⟫_ℂ := by
    rw [tsum_prod_antidiagonal F hprod]
    have ha (n : ℕ) : (∑ p ∈ Finset.antidiagonal n, F p) =
        ((conj z + z) ^ n / (n.factorial : ℂ)) * ⟪(x : H), ((A ^ n) x : H)⟫_ℂ := by
      rw [← antidiagonal_exp_coeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      simp only [F, f, coefficient, inner_smul_left, inner_smul_right, map_div₀, map_pow, map_natCast,
        inner_count_powers A hA, hp']
      ring
    simp_rw [ha, hz]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  have hsq : ‖∑' n, f n‖ ^ 2 = ‖(x : H)‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner, htotal, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A symmetric operator with an invariant dense core and a common positive
analytic radius has dense ranges at both imaginary unit shifts. -/
theorem dense_range_imaginary_shifts_of_analytic_core (A : D →ₗ[ℂ] D) (hD : Dense (D : Set H))
    (hA : ∀ x y : D, ⟪(A x : H), (y : H)⟫_ℂ = ⟪(x : H), (A y : H)⟫_ℂ)
    {R : ℝ} (hR : 0 < R)
    (hseries : ∀ (x : D) (z : ℂ), ‖z‖ < R →
      Summable fun n => ‖(z ^ n / (n.factorial : ℂ)) • ((A ^ n) x : H)‖)
    (b : ℂ) (hb : b = Complex.I ∨ b = -Complex.I) :
    DenseRange (fun x : D => (A x : H) + b • (x : H)) := by
  let T := D.subtype.comp A + b • D.subtype
  change Dense (LinearMap.range T : Set H)
  let K := (LinearMap.range T).topologicalClosure
  have hKSet : (K : Set H) = closure (LinearMap.range T : Set H) := rfl
  have hK : Kᗮ = ⊥ := by
    refine le_antisymm (fun y hy => ?_) bot_le
    have hy0 (x : D) : ⟪y, (A x : H)⟫_ℂ = -b * ⟪y, (x : H)⟫_ℂ := by
      have hz := Submodule.inner_left_of_mem_orthogonal
        ((LinearMap.range T).le_topologicalClosure (LinearMap.mem_range_self T x)) hy
      change ⟪y, (A x : H) + b • (x : H)⟫_ℂ = 0 at hz
      rw [inner_add_right, inner_smul_right] at hz
      linear_combination hz
    have hp (x : D) (n : ℕ) : ⟪y, ((A ^ n) x : H)⟫_ℂ = (-b) ^ n * ⟪y, (x : H)⟫_ℂ := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ' A, Module.End.mul_apply, hy0, ih, pow_succ', mul_assoc]
    let t := R / 2
    let z := (t : ℂ) * b
    have ht : 0 < t := half_pos hR
    have hbNorm : ‖b‖ = 1 := by rcases hb with rfl | rfl <;> simp
    have hzNorm : ‖z‖ < R := by
      dsimp only [z]
      rw [norm_mul, hbNorm, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact half_lt_self hR
    have hz : conj z + z = 0 := by
      rcases hb with rfl | rfl <;> simp [z, map_mul]
    have hzExp : z * (-b) = (t : ℂ) := by
      have hbb : b * (-b) = 1 := by
        rcases hb with rfl | rfl <;> simp [← pow_two, Complex.I_sq]
      change (t : ℂ) * b * (-b) = (t : ℂ)
      rw [mul_assoc, hbb, mul_one]
    have htest (x : D) : Real.exp t * ‖⟪y, (x : H)⟫_ℂ‖ ≤ ‖y‖ * ‖(x : H)‖ := by
      let f := coefficient A x z
      have hf : Summable fun n => ‖f n‖ := hseries x z hzNorm
      have hnorm := norm_analytic_series_eq A hA x hz hf
      have hpair : ⟪y, ∑' n, f n⟫_ℂ = (Real.exp t : ℂ) * ⟪y, (x : H)⟫_ℂ := by
        have hm := hf.of_norm.hasSum.mapL (innerSL ℂ y)
        have hscalar : HasSum (fun n : ℕ => ((t : ℂ) ^ n / (n.factorial : ℂ)) * ⟪y, (x : H)⟫_ℂ)
            ((Real.exp t : ℂ) * ⟪y, (x : H)⟫_ℂ) := by
          rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
          exact (NormedSpace.expSeries_div_hasSum_exp (t : ℂ)).mul_right _
        refine hm.unique (hscalar.congr_fun fun n => ?_)
        simp only [f, coefficient, innerSL_apply_apply, inner_smul_right, hp]
        rw [← hzExp, mul_pow]
        ring
      have hh := norm_inner_le_norm (𝕜 := ℂ) y (∑' n, f n)
      rw [hpair, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg t), hnorm] at hh
      exact hh
    have hclosed : IsClosed {v : H | Real.exp t * ‖⟪y,v⟫_ℂ‖ ≤ ‖y‖ * ‖v‖} :=
      isClosed_le (continuous_const.mul (continuous_const.inner continuous_id).norm)
        (continuous_const.mul continuous_norm)
    have hself := closure_minimal (fun x hx => htest ⟨x, hx⟩) hclosed (hD y)
    change Real.exp t * ‖⟪y,y⟫_ℂ‖ ≤ ‖y‖ * ‖y‖ at hself
    rw [inner_self_eq_norm_sq_to_K] at hself
    change Real.exp t * ‖(((‖y‖ : ℝ) : ℂ) ^ 2)‖ ≤ ‖y‖ * ‖y‖ at hself
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y), ← pow_two] at hself
    have hExp : 1 < Real.exp t := by simpa using Real.exp_lt_exp.mpr ht
    have hynorm : ‖y‖ = 0 := by
      by_contra hyne
      have hh := mul_lt_mul_of_pos_right hExp (sq_pos_of_ne_zero hyne)
      rw [one_mul] at hh
      exact (not_lt_of_ge hself) hh
    simp [norm_eq_zero.mp hynorm]
  have hTop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hK
  rw [dense_iff_closure_eq, ← hKSet, hTop]
  rfl

end QG.Scalar.Scattering
