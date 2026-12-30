import QG.Scalar.Geometry.Normalization.PriorGaussianVacuum
import Mathlib.Analysis.Fourier.LpSpace

/-! Momentum modulations of a bounded nonvanishing Schrödinger vector are total. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate FourierTransform SchwartzMap InnerProductSpace Topology

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel Oscillator

variable {n : ℕ}

private theorem fourier_ae_zero {f : Coord n → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) (hf : 𝓕 f = 0) : f =ᵐ[volume] 0 := by
  let u : Osc n := h₂.toLp f
  let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure (Coord n)) 2
  have hD : D (𝓕 u) = 0 := by
    change (Lp.toTemperedDistribution (𝓕 u) : 𝓢'(Coord n, ℂ)) = 0
    rw [← Lp.fourier_toTemperedDistribution_eq]
    ext g
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, SchwartzMap.fourier_coe]
    calc
      _ = ∫ x : Coord n, (𝓕 (g : Coord n → ℂ)) x • f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [show u x = f x from hx]
      _ = ∫ x : Coord n, f x • (𝓕 (g : Coord n → ℂ)) x := by simp only [smul_eq_mul, mul_comm]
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

private theorem fourier_from_momentum {hbar : ℝ} (hh : hbar ≠ 0) (w v : Osc n) (ξ : Coord n) :
    𝓕 (fun x => conj (w x) * v x) ξ =
      ⟪weylCoord hbar 0 ((2 * Real.pi * hbar) • ξ) w, v⟫_ℂ := by
  let p : Coord n := (2 * Real.pi * hbar) • ξ
  rw [Real.fourier_eq', L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weylCoord_apply hbar 0 p w] with x hx
  have hScale : ⟪p, x⟫_ℝ / hbar = 2 * Real.pi * ⟪x, ξ⟫_ℝ := by
    change ⟪(2 * Real.pi * hbar) • ξ, x⟫_ℝ / hbar = _
    rw [real_inner_smul_left, real_inner_comm ξ x]
    field_simp
  have hPhase : conj (Complex.I * ((⟪p, x⟫_ℝ / hbar : ℝ) : ℂ)) =
      (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℂ) * Complex.I := by
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, hScale]
    push_cast
    ring
  simp only [smul_zero, sub_zero] at hx
  rw [RCLike.inner_apply, hx, map_mul, ← Complex.exp_conj, hPhase]
  simp only [smul_eq_mul, mul_comm, mul_assoc]

/-- The momentum modulations of a bounded, almost everywhere nonzero
vector span a dense subspace of the Lebesgue Schrödinger `L²` space. -/
theorem momentum_total_of_bounded_nonzero {hbar : ℝ} (hh : hbar ≠ 0) (w : Osc n)
    (hBound : ∃ C : ℝ, ∀ᵐ x ∂volume, ‖w x‖ ≤ C) (hNonzero : ∀ᵐ x ∂volume, w x ≠ 0) :
    Recognition.Total (fun p : Coord n => weylCoord hbar 0 p w) := by
  rw [Recognition.totalSpan]
  let S := Submodule.span ℂ (Set.range fun p : Coord n => weylCoord hbar 0 p w)
  have hS : Sᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    let f : Coord n → ℂ := fun x => conj (w x) * v x
    have h₁ : Integrable f := by
      simpa only [f, RCLike.inner_apply, mul_comm] using L2.integrable_inner (𝕜 := ℂ) w v
    have h₂ : MemLp f 2 volume := by
      obtain ⟨C, hC⟩ := hBound
      refine ((Lp.memLp v).norm.const_mul C).mono'
        ((Lp.memLp w).aestronglyMeasurable.star.mul (Lp.memLp v).aestronglyMeasurable) ?_
      filter_upwards [hC] with x hx
      simpa only [f, norm_mul, Complex.norm_conj] using mul_le_mul_of_nonneg_right hx (norm_nonneg (v x))
    have hf : 𝓕 f = 0 := by
      funext ξ
      rw [show 𝓕 f ξ = _ from fourier_from_momentum hh w v ξ]
      exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨_, rfl⟩)
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [fourier_ae_zero h₁ h₂ hf, hNonzero] with x hx hn
    exact (mul_eq_zero.mp (show f x = 0 from hx)).resolve_left (star_ne_zero.mpr hn)
  have hTop := Submodule.topologicalClosure_eq_top_iff.mpr hS
  apply dense_iff_closure_eq.mpr
  change closure (↑S : Set (Osc n)) = Set.univ
  exact congrArg (fun T : Submodule ℂ (Osc n) => (T : Set (Osc n))) hTop

/-- The full Weyl orbit is total as soon as its momentum slice is total. -/
theorem weyl_total_of_bounded_nonzero {hbar : ℝ} (hh : hbar ≠ 0) (w : Osc n)
    (hBound : ∃ C : ℝ, ∀ᵐ x ∂volume, ‖w x‖ ≤ C) (hNonzero : ∀ᵐ x ∂volume, w x ≠ 0) :
    Recognition.Total (fun z : Coord n × Coord n => weylCoord hbar z.1 z.2 w) := by
  rw [Recognition.totalSpan]
  apply ((Recognition.totalSpan _).mp (momentum_total_of_bounded_nonzero hh w hBound hNonzero)).mono
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  exact ⟨(0, p), rfl⟩

/-- The displaced normalized Gaussians are total in the finite oscillator. -/
theorem oscillatorVacuum_total :
    Recognition.Total (fun z : Coord n × Coord n => weylCoord (1 / 2) z.1 z.2 (oscillatorVacuum : Osc n)) := by
  obtain ⟨A, hA, hGauss⟩ := oscillatorVacuum_gaussian (n := n)
  refine weyl_total_of_bounded_nonzero (by norm_num) _ ⟨A, ?_⟩ ?_
  · filter_upwards [hGauss] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.le (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  · filter_upwards [hGauss] with x hx
    rw [hx]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hA.ne' (Real.exp_ne_zero _))

end QG.Scalar.Geometry.PriorGaussian
