import QG.Scalar.Geometry.Dirichlet.Fourier
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Finite-order smoothness of spatial modulation in the uniform norm
of bounded Fourier symbols. -/

noncomputable section
open Filter Asymptotics
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

abbrev FourierSymbol := BoundedContinuousFunction Space3 ℂ

private theorem phase_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem phase_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem phase_remainder (t : ℝ) : ‖cis t - 1 - (t : ℂ) * Complex.I‖ ≤ 3 * ‖t‖ ^ 2 := by
  have hn : ‖(t : ℂ) * Complex.I‖ = ‖t‖ := by simp
  by_cases h : ‖t‖ ≤ 1
  · have hb := Complex.norm_exp_sub_one_sub_id_le (hn.symm ▸ h)
    rw [hn] at hb
    exact (by simpa only [cis, mul_comm Complex.I] using hb.trans (by nlinarith [sq_nonneg ‖t‖]))
  · calc
    _ ≤ ‖cis t - 1‖ + ‖(t : ℂ) * Complex.I‖ := norm_sub_le _ _
    _ ≤ ‖cis t‖ + ‖(1 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by
      rw [phase_norm, norm_one, hn]
      have ht : 1 < ‖t‖ := lt_of_not_ge h
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (norm_nonneg t)]

/-- Multiply a bounded Fourier symbol by the unit-modulus spatial phase. -/
def modulateSymbol (w : FourierSymbol) (x : Space3) : FourierSymbol :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun k => cis ⟪k, x⟫_ℝ * w k)
    ((show Continuous (fun k : Space3 => cis ⟪k, x⟫_ℝ) by unfold cis; fun_prop).mul w.continuous)
    ‖w‖ (fun k => by simpa only [norm_mul, phase_norm, one_mul] using w.norm_coe_le_norm k)

theorem modulateSymbol_apply (w : FourierSymbol) (x k : Space3) :
    modulateSymbol w x k = cis ⟪k, x⟫_ℝ * w k := rfl

private def momentSymbol (w : FourierSymbol) (C : ℝ)
    (h : ∀ k : Space3, ‖k‖ * ‖w k‖ ≤ C) (j : Axis) : FourierSymbol :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun k : Space3 => (k j : ℂ) * Complex.I * w k)
    ((show Continuous (fun k : Space3 => (k j : ℂ) * Complex.I) by fun_prop).mul w.continuous) C
    (fun k => by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, mul_one]
      exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le k j) (norm_nonneg _)).trans (h k))

private theorem momentSymbol_apply (w : FourierSymbol) (C : ℝ)
    (h : ∀ k : Space3, ‖k‖ * ‖w k‖ ≤ C) (j : Axis) (k : Space3) :
    momentSymbol w C h j k = (k j : ℂ) * Complex.I * w k := rfl

private def modulateSymbolDeriv (w : FourierSymbol) (C : ℝ)
    (h : ∀ k : Space3, ‖k‖ * ‖w k‖ ≤ C) (x : Space3) : Space3 →L[ℝ] FourierSymbol :=
  ∑ j : Axis, (EuclideanSpace.proj j).smulRight (modulateSymbol (momentSymbol w C h j) x)

private theorem modulateSymbolDeriv_apply (w : FourierSymbol) (C : ℝ)
    (h : ∀ k : Space3, ‖k‖ * ‖w k‖ ≤ C) (x u k : Space3) :
    modulateSymbolDeriv w C h x u k = cis ⟪k, x⟫_ℝ * (⟪k, u⟫_ℝ : ℂ) * Complex.I * w k := by
  change (∑ j : Axis, (EuclideanSpace.proj j).smulRight (modulateSymbol (momentSymbol w C h j) x)) u k = _
  have he : (∑ j : Axis, u j • modulateSymbol (momentSymbol w C h j) x) k =
      ∑ j : Axis, (u j : ℂ) * modulateSymbol (momentSymbol w C h j) x k := by
    change BoundedContinuousFunction.evalCLM ℝ k (∑ j : Axis, u j • modulateSymbol (momentSymbol w C h j) x) = _
    rw [map_sum]
    simp only [map_smul, Complex.real_smul]
    rfl
  rw [sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
  rw [he]
  simp only [modulateSymbol_apply, momentSymbol_apply, PiLp.inner_apply, RCLike.inner_apply',
    conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem modulateSymbol_hasFDerivAt (w : FourierSymbol) {C D : ℝ}
    (hC : ∀ k : Space3, ‖k‖ * ‖w k‖ ≤ C) (hD₀ : 0 ≤ D)
    (hD : ∀ k : Space3, ‖k‖ ^ 2 * ‖w k‖ ≤ D) (x : Space3) :
    HasFDerivAt (modulateSymbol w) (modulateSymbolDeriv w C hC x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (IsBigO.of_bound (3 * D) (?_ : ∀ᶠ u in 𝓝 (0 : Space3),
      ‖modulateSymbol w (x + u) - modulateSymbol w x - modulateSymbolDeriv w C hC x u‖ ≤
        (3 * D) * ‖‖u‖ ^ 2‖)).trans_isLittleO (isLittleO_norm_pow_id one_lt_two)
  refine .of_forall fun u => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun k => ?_
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, modulateSymbol_apply,
    modulateSymbolDeriv_apply, inner_add_right, phase_add, Real.norm_of_nonneg (sq_nonneg ‖u‖)]
  have he : cis ⟪k, x⟫_ℝ * cis ⟪k, u⟫_ℝ * w k - cis ⟪k, x⟫_ℝ * w k -
      cis ⟪k, x⟫_ℝ * (⟪k, u⟫_ℝ : ℂ) * Complex.I * w k =
      cis ⟪k, x⟫_ℝ * (cis ⟪k, u⟫_ℝ - 1 - (⟪k, u⟫_ℝ : ℂ) * Complex.I) * w k := by ring
  rw [he, norm_mul, norm_mul, phase_norm, one_mul]
  calc
    _ ≤ 3 * ‖⟪k, u⟫_ℝ‖ ^ 2 * ‖w k‖ := mul_le_mul_of_nonneg_right (phase_remainder _) (norm_nonneg _)
    _ ≤ 3 * (‖k‖ * ‖u‖) ^ 2 * ‖w k‖ := by gcongr; exact norm_inner_le_norm k u
    _ = 3 * (‖k‖ ^ 2 * ‖w k‖) * ‖u‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; exact hD k

/-- Uniformly bounded moments through order `n+2` give `C^n` modulation
in the uniform norm, including directions that change the spatial point. -/
theorem modulateSymbol_contDiff (n : ℕ) (w : FourierSymbol)
    (hw : ∀ j ≤ n + 2, ∃ C ≥ (0 : ℝ), ∀ k : Space3, ‖k‖ ^ j * ‖w k‖ ≤ C) :
    ContDiff ℝ n (modulateSymbol w) := by
  induction n generalizing w with
  | zero =>
    obtain ⟨C, _, hC⟩ := hw 1 (by omega)
    obtain ⟨D, hD₀, hD⟩ := hw 2 (by omega)
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (modulateSymbol_hasFDerivAt w (fun k => by simpa only [pow_one] using hC k) hD₀ hD x).continuousAt)
  | succ n ih =>
    obtain ⟨C, _, hC⟩ := hw 1 (by omega)
    obtain ⟨D, hD₀, hD⟩ := hw 2 (by omega)
    have hC' (k : Space3) : ‖k‖ * ‖w k‖ ≤ C := by simpa only [pow_one] using hC k
    have hd (x : Space3) := modulateSymbol_hasFDerivAt w hC' hD₀ hD x
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (modulateSymbol w) = modulateSymbolDeriv w C hC' from funext fun x => (hd x).fderiv]
    unfold modulateSymbolDeriv
    apply ContDiff.sum
    intro j _
    apply contDiff_const.smulRight
    apply ih
    intro l hl
    obtain ⟨K, hK, hbound⟩ := hw (l + 1) (by omega)
    refine ⟨K, hK, fun k => ?_⟩
    simp only [momentSymbol_apply, norm_mul, Complex.norm_I, Complex.norm_real, mul_one]
    calc
      _ ≤ ‖k‖ ^ l * (‖k‖ * ‖w k‖) := by
        gcongr
        exact PiLp.norm_apply_le k j
      _ = ‖k‖ ^ (l + 1) * ‖w k‖ := by rw [pow_succ, mul_assoc]
      _ ≤ _ := hbound k

end QG.Scalar.Geometry.Dirichlet
