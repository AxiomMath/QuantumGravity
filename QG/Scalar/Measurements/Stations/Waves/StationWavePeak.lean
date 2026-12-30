import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Filter Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationWavePeak_second_nonpos {g : ℝ → ℝ} {y : ℝ}
    (hMax : IsLocalMax g y) (hDiff : DifferentiableAt ℝ g y) :
    deriv (deriv g) y ≤ 0 := by
  by_contra! hPos
  have hRight := deriv_pos_right_of_sign_deriv
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hPos hMax.deriv_eq_zero))
  have hMaxRight : ∀ᶠ t in 𝓝[>] y, g t ≤ g y := nhdsWithin_le_nhds hMax
  obtain ⟨z, hz, hInterval⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hRight.and hMaxRight)
  have hCont : ContinuousOn g (Icc y z) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he | ht'
    · subst t
      exact hDiff.continuousAt.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero
        (hInterval ⟨ht', ht.2⟩).1.ne').continuousAt.continuousWithinAt
  obtain ⟨t, ht, hSlope⟩ := exists_deriv_eq_slope g hz hCont
    (fun t ht => (differentiableAt_of_deriv_ne_zero
      (hInterval ⟨ht.1, ht.2.le⟩).1.ne').differentiableWithinAt)
  have hInc := (hInterval ⟨ht.1, ht.2.le⟩).1
  rw [hSlope] at hInc
  exact hInc.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hInterval ⟨hz, le_rfl⟩).2) (sub_nonneg.mpr hz.le))

/-- Bound the complex residual at a weighted interior maximum. -/
theorem stationWavePeak {d : ℝ} {f : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 d))
    (h₀ : f 0 = 0) (hd : ∀ y ∈ Ioo (0:ℝ) d,
      DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) d) (hx₀ : 0 < ‖f x‖) :
    ∃ y ∈ Ioo (0:ℝ) d, (d-x)^2 * ‖f x‖ ≤ (d-y)^2 * ‖f y‖ ∧
      ∀ a : ℝ, ∀ w ≥ (0:ℝ), a * ((d-y)^2 * ‖f y‖) ≤
        6*w*‖f y‖ + (d-y)^2 * ‖w • deriv (deriv f) y - a • f y‖ := by
  let B (r : ℝ) := (d - r)^2
  let B' (r : ℝ) := -2 * (d - r)
  have hB (r : ℝ) : HasDerivAt B (B' r) r := by
    have hSub : HasDerivAt (fun t : ℝ => d - t) (-1) r := by
      simpa using (hasDerivAt_const r d).fun_sub (hasDerivAt_id r)
    convert hSub.fun_pow 2 using 1
    norm_num [B']
  have hB' (r : ℝ) : HasDerivAt B' 2 r := by
    simpa [B'] using ((hasDerivAt_const r d).sub (hasDerivAt_id r)).const_mul (-2)
  have hxClosed : x ∈ Icc (0 : ℝ) d := ⟨hx.1.le, hx.2.le⟩
  obtain ⟨y, hyClosed, hyMax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hxClosed⟩
    ((by fun_prop : Continuous B).continuousOn.mul hc.norm)
  have hDominates : B x * ‖f x‖ ≤ B y * ‖f y‖ := hyMax hxClosed
  have hPos : 0 < B y * ‖f y‖ :=
    (mul_pos (pow_pos (sub_pos.mpr hx.2) 2) hx₀).trans_le hDominates
  have hy : y ∈ Ioo (0 : ℝ) d := by
    refine ⟨lt_of_le_of_ne hyClosed.1 ?_, lt_of_le_of_ne hyClosed.2 ?_⟩
    · intro he
      subst y
      simp [h₀] at hPos
    · intro he
      subst y
      simp [B] at hPos
  have hyNorm : 0 < ‖f y‖ := pos_of_mul_pos_right hPos (sq_nonneg (d - y))
  refine ⟨y, hy, hDominates, ?_⟩
  let c : ℂ := conj (f y) / (‖f y‖ : ℂ)
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c)
  have hUnit : ‖c‖ = 1 := by
    dsimp only [c]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hyNorm.le,
      div_self hyNorm.ne']
  have hLBound (v : ℂ) : L v ≤ ‖v‖ := by
    change (c * v).re ≤ ‖v‖
    simpa only [norm_mul, hUnit, one_mul] using Complex.re_le_norm (c * v)
  have hTouch : L (f y) = ‖f y‖ := by
    change ((conj (f y) / (‖f y‖ : ℂ)) * f y).re = ‖f y‖
    rw [div_mul_eq_mul_div, Complex.conj_mul', Complex.div_ofReal_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    exact (div_eq_iff hyNorm.ne').mpr (pow_two ‖f y‖)
  let g (r : ℝ) := B r * L (f r)
  let g' (r : ℝ) := B' r * L (f r) + B r * L (deriv f r)
  have hMaxOn : IsMaxOn g (Icc 0 d) y := by
    intro r hr
    change B r * L (f r) ≤ B y * L (f y)
    rw [hTouch]
    exact (mul_le_mul_of_nonneg_left (hLBound _) (sq_nonneg (d - r))).trans (hyMax hr)
  have hMax := hMaxOn.isLocalMax (Icc_mem_nhds hy.1 hy.2)
  have hLDeriv {v : ℝ → ℂ} {v' : ℂ} {r : ℝ} (hv : HasDerivAt v v' r) :
      HasDerivAt (fun t => L (v t)) (L v') r :=
    L.hasFDerivAt.comp_hasDerivAt r hv
  have hFirst (r : ℝ) (hr : r ∈ Ioo (0:ℝ) d) : HasDerivAt g (g' r) r :=
    (hB r).fun_mul (hLDeriv (hd r hr).1.hasDerivAt)
  have hSecond : HasDerivAt g'
      (2 * L (f y) + 2 * B' y * L (deriv f y) + B y * L (deriv (deriv f) y)) y := by
    convert ((hB' y).fun_mul (hLDeriv (hd y hy).1.hasDerivAt)).add
      ((hB y).fun_mul (hLDeriv (hd y hy).2.hasDerivAt)) using 1
    ring
  have hEvent : deriv g =ᶠ[𝓝 y] g' := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with r hr
    exact (hFirst r hr).deriv
  have hSecondBound :
      2 * L (f y) + 2 * B' y * L (deriv f y) + B y * L (deriv (deriv f) y) ≤ 0 := by
    rw [← hSecond.deriv, ← hEvent.deriv_eq]
    exact stationWavePeak_second_nonpos hMax (hFirst y hy).differentiableAt
  have hFirstZero := hMax.hasDerivAt_eq_zero (hFirst y hy)
  have hLin : (d - y) * L (deriv f y) = 2 * ‖f y‖ := by
    have hProd : (d - y) * ((d - y) * L (deriv f y) - 2 * ‖f y‖) = 0 := by
      dsimp [g', B, B'] at hFirstZero
      rw [hTouch] at hFirstZero
      nlinarith only [hFirstZero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left (sub_pos.mpr hy.2).ne')
  have hBound : (d-y)^2 * L (deriv (deriv f) y) ≤ 6 * ‖f y‖ := by
    dsimp [B, B'] at hSecondBound
    rw [hTouch] at hSecondBound
    nlinarith only [hSecondBound, hLin]
  intro a w hw
  have hResidual := hLBound (a • f y - w • deriv (deriv f) y)
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hTouch, norm_sub_rev] at hResidual
  have hScaled := mul_le_mul_of_nonneg_left hResidual (sq_nonneg (d - y))
  have hPrice := mul_le_mul_of_nonneg_left hBound hw
  nlinarith only [hScaled, hPrice]

end QG.Scalar.Measurements.Stations
