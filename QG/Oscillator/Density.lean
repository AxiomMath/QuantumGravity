import QG.Oscillator.Hermite
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space

/-! Density of the polynomial Gaussians in the Lebesgue Schrödinger representation. -/

noncomputable section

open Filter MeasureTheory MvPolynomial
open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexInnerProductSpace Topology

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ}

private theorem memLp_tilted_gaussian (hh : 0 < hbar) (w : Coord n) :
    MemLp (fun x : Coord n => Real.exp (-‖x‖ ^ 2 / (2 * hbar) + ⟪x, w⟫)) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    (Continuous.aestronglyMeasurable (by fun_prop))).2
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := ((hbar⁻¹ : ℝ) : ℂ)) (by simpa using inv_pos.mpr hh) (2 : ℂ) w
  refine h.norm.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, sub_zero, pow_two, Nat.cast_ofNat]
  rw [real_inner_comm w x]
  field_simp
  ring

private theorem gaussian_norm (hbar : ℝ) (x : Coord n) :
    ‖gaussian hbar x‖ = Real.exp (-‖x‖ ^ 2 / (2 * hbar)) := by
  rw [gaussian, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem integrable_exponential_bound (hh : 0 < hbar) (w : Coord n) (v : Osc n) :
    Integrable (fun x : Coord n => Real.exp |⟪x, w⟫| * ‖gaussian hbar x * v x‖) := by
  let g : Coord n → ℝ := fun x => Real.exp (-‖x‖ ^ 2 / (2 * hbar) + |⟪x, w⟫|)
  have hg : MemLp g 2 volume := by
    refine ((memLp_tilted_gaussian hh w).add (memLp_tilted_gaussian hh (-w))).mono'
      (Continuous.aestronglyMeasurable (by unfold g; fun_prop)) ?_
    filter_upwards with x
    simp only [g, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply, inner_neg_right]
    by_cases hx : 0 ≤ ⟪x, w⟫
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg (lt_of_not_ge hx)]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  refine (hg.integrable_mul (Lp.memLp v).norm).congr (Filter.Eventually.of_forall fun x => ?_)
  change g x * ‖v x‖ = _
  simp only [g, norm_mul, gaussian_norm, Real.exp_add]
  ring

private theorem exp_partial_norm_le (z : ℂ) (m : ℕ) :
    ‖∑ k ∈ Finset.range m, z ^ k / (k.factorial : ℂ)‖ ≤ Real.exp ‖z‖ := by
  calc
    _ ≤ ∑ k ∈ Finset.range m, ‖z ^ k / (k.factorial : ℂ)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range m, ‖z‖ ^ k / (k.factorial : ℝ) := by
      simp only [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ _ := Real.sum_le_exp_of_nonneg (norm_nonneg _) _

private theorem tendsto_exp_partial (z : ℂ) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, z ^ k / (k.factorial : ℂ))
      atTop (𝓝 (Complex.exp z)) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  simp_rw [smul_eq_mul, ← div_eq_inv_mul]
  exact (NormedSpace.expSeries_div_summable z).hasSum.tendsto_sum_nat

private def phasePoly (w : Coord n) : CorePoly n :=
  C (-Complex.I) * ∑ i : Fin n, C (w i : ℂ) * X i

private theorem conj_polyAt_phase (w x : Coord n) (k : ℕ) :
    starRingEnd ℂ (polyAt (phasePoly w ^ k) x) = ((⟪x, w⟫ : ℝ) * Complex.I) ^ k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [phasePoly, polyAt, dotProduct, Complex.ofReal_sum, mul_comm Complex.I]

private theorem fourier_zero_of_moments (hh : 0 < hbar) (v : Osc n)
    (hm : ∀ p : CorePoly n,
      Integrable (fun x : Coord n => starRingEnd ℂ (polyAt p x) * (gaussian hbar x * v x)) ∧
      (∫ x : Coord n, starRingEnd ℂ (polyAt p x) * (gaussian hbar x * v x)) = 0) :
    𝓕 (fun x : Coord n => gaussian hbar x * v x) = 0 := by
  funext ξ
  rw [Real.fourier_eq']
  change (∫ x : Coord n, Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫)) * Complex.I) *
    (gaussian hbar x * v x)) = 0
  let w := (-2 * Real.pi) • ξ
  let z : Coord n → ℂ := fun x => (⟪x, w⟫ : ℝ) * Complex.I
  have hz (x : Coord n) : (↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I = z x := by
    simp [z, w, real_inner_smul_right]
  simp_rw [hz]
  let F : ℕ → Coord n → ℂ := fun m x =>
    (∑ k ∈ Finset.range m, z x ^ k / (k.factorial : ℂ)) * (gaussian hbar x * v x)
  have hterm (k : ℕ) :
      Integrable (fun x : Coord n => (z x ^ k / (k.factorial : ℂ)) * (gaussian hbar x * v x)) ∧
      (∫ x : Coord n, (z x ^ k / (k.factorial : ℂ)) * (gaussian hbar x * v x)) = 0 := by
    have he (x : Coord n) : z x ^ k = starRingEnd ℂ (polyAt (phasePoly w ^ k) x) :=
      (conj_polyAt_phase w x k).symm
    simp_rw [he, div_eq_inv_mul, mul_assoc]
    exact ⟨(hm _).1.const_mul _, by rw [integral_const_mul, (hm _).2, mul_zero]⟩
  have hF (m : ℕ) :
      (fun x => F m x) =
        fun x => ∑ k ∈ Finset.range m,
          (z x ^ k / (k.factorial : ℂ)) * (gaussian hbar x * v x) := by
    funext x
    exact Finset.sum_mul _ _ _
  have hInt (m : ℕ) : (∫ x : Coord n, F m x) = 0 := by
    rw [hF m, integral_finsetSum _ (fun k _ => (hterm k).1)]
    simp only [(hterm _).2, Finset.sum_const_zero]
  have hconv : Tendsto (fun m => ∫ x : Coord n, F m x) atTop
      (𝓝 (∫ x : Coord n, Complex.exp (z x) * (gaussian hbar x * v x))) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ (integrable_exponential_bound hh w v) ?_ ?_
    · intro m
      change AEStronglyMeasurable (fun x => F m x) volume
      rw [hF m]
      exact (integrable_finsetSum _ (fun k _ => (hterm k).1)).aestronglyMeasurable
    · intro m
      filter_upwards with x
      have hnorm : ‖z x‖ = |⟪x, w⟫| := by
        simp [z, Complex.norm_real, Real.norm_eq_abs]
      rw [show F m x = _ from rfl, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← hnorm]
      exact exp_partial_norm_le _ _
    · filter_upwards with x
      exact (tendsto_exp_partial (z x)).mul_const _
  simp_rw [hInt] at hconv
  exact tendsto_nhds_unique hconv tendsto_const_nhds

private theorem fourier_unique {f : Coord n → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) (hf : 𝓕 f = 0) : f =ᵐ[volume] 0 := by
  let u : Osc n := h₂.toLp f
  let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure (Coord n)) 2
  have hD : D (𝓕 u) = 0 := by
    change (Lp.toTemperedDistribution (𝓕 u) : 𝓢'(Coord n, ℂ)) = 0
    rw [← Lp.fourier_toTemperedDistribution_eq]
    ext g
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    change (∫ x : Coord n, (𝓕 g) x • u x) = 0
    rw [SchwartzMap.fourier_coe]
    calc
      _ = ∫ x : Coord n, (𝓕 (g : Coord n → ℂ)) x • f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [show u x = f x from hx]
      _ = ∫ x : Coord n, f x • (𝓕 (g : Coord n → ℂ)) x := by
        simp only [smul_eq_mul, mul_comm]
      _ = ∫ x : Coord n, (𝓕 f) x • g x := by
        symm
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ (Coord n)) Real.continuous_fourierChar continuous_inner h₁ g.integrable
      _ = 0 := by simp [hf]
  have hzero : 𝓕 u = 0 := by
    have hmem : 𝓕 u ∈ D.toLinearMap.ker := LinearMap.mem_ker.mpr hD
    rw [show D.toLinearMap.ker = ⊥ from Lp.ker_toTemperedDistributionCLM_eq_bot] at hmem
    exact hmem
  have hu : u = 0 := (Lp.fourierTransformₗᵢ (Coord n) ℂ).injective (by
    change 𝓕 u = (Lp.fourierTransformₗᵢ (Coord n) ℂ) 0
    rw [hzero, map_zero])
  exact h₂.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hu)

/-- A linear realization of the polynomial Gaussians has dense range in Lebesgue $L^2$. -/
theorem dense_realization (hh : 0 < hbar) (R : CorePoly n →ₗ[ℂ] Osc n)
    (hR : ∀ p, ∀ᵐ x ∂volume, R p x = realize hbar p x) : DenseRange R := by
  have hbot : R.rangeᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have hm (p : CorePoly n) :
        Integrable (fun x : Coord n => starRingEnd ℂ (polyAt p x) * (gaussian hbar x * v x)) ∧
        (∫ x : Coord n, starRingEnd ℂ (polyAt p x) * (gaussian hbar x * v x)) = 0 := by
      have he : (fun x : Coord n => inner ℂ (R p x) (v x)) =ᵐ[volume]
          fun x => starRingEnd ℂ (polyAt p x) * (gaussian hbar x * v x) := by
        filter_upwards [hR p] with x hx
        rw [RCLike.inner_apply, hx, realize_apply, map_mul, gaussian, Complex.conj_ofReal]
        ring
      refine ⟨(L2.integrable_inner (𝕜 := ℂ) (R p) v).congr he, ?_⟩
      rw [← integral_congr_ae he, ← L2.inner_def]
      exact (Submodule.mem_orthogonal _ _).1 hv _ (R.mem_range_self p)
    have h₁ : Integrable (fun x : Coord n => gaussian hbar x * v x) := by
      simpa [polyAt] using (hm 1).1
    have h₂ : MemLp (fun x : Coord n => gaussian hbar x * v x) 2 volume := by
      have hvLp := Lp.memLp v
      refine hvLp.norm.mono'
        ((gaussian_diff hbar).continuous.aestronglyMeasurable.mul hvLp.aestronglyMeasurable) ?_
      filter_upwards with x
      have hg : ‖gaussian hbar x‖ ≤ 1 := by
        rw [gaussian_norm, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      simpa only [norm_mul, one_mul] using mul_le_mul_of_nonneg_right hg (norm_nonneg (v x))
    have hzero := fourier_unique h₁ h₂ (fourier_zero_of_moments hh v hm)
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hzero] with x hx
    exact (mul_eq_zero.mp hx).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  have htop := Submodule.topologicalClosure_eq_top_iff.mpr hbot
  apply dense_iff_closure_eq.mpr
  change closure (↑R.range : Set (Osc n)) = Set.univ
  exact congrArg (fun S : Submodule ℂ (Osc n) => (S : Set (Osc n))) htop

end QG.Oscillator
