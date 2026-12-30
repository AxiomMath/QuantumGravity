import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A tested Hilbert derivative with bounded slopes differentiates the
squared norm. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet

/-- The row derivative tested by bounded real linear functionals, together
with a local bound on the norms of its difference quotients. -/
structure RadialForwardWeakSlope {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : ℝ → H) (v : H) (t : ℝ) : Prop where
  tested : ∀ W : H →L[ℝ] ℝ, HasDerivAt (fun s => W (f s)) (W v) t
  bounded : ∃ C ≥ (0 : ℝ), ∀ᶠ s in 𝓝[≠] t, ‖slope f t s‖ ≤ C

theorem RadialForwardWeakSlope.norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : ℝ → H} {v : H} {t : ℝ}
    (h : RadialForwardWeakSlope f v t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * ⟪f t,v⟫_ℝ) t := by
  obtain ⟨C,_,hBound⟩ := h.bounded
  let e (s : ℝ) := ‖f s - f t‖ ^ 2
  have he : HasDerivAt e 0 t := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have hSmall : Tendsto (fun s : ℝ => C^2 * |s-t|) (𝓝[≠] t) (𝓝 0) := by
      have hCont : Continuous (fun s : ℝ => C^2 * |s-t|) :=
        continuous_const.mul (continuous_id.sub continuous_const).abs
      exact (by simpa only [sub_self,abs_zero,mul_zero] using (hCont.continuousAt (x := t)).tendsto :
        Tendsto (fun s : ℝ => C^2 * |s-t|) (𝓝 t) (𝓝 0)).mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' _ hSmall
    filter_upwards [hBound,self_mem_nhdsWithin (a := t) (s := ({t} : Set ℝ)ᶜ)] with s hs hst
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
    have hEq : (s-t) • slope f t s = f s - f t := by
      rw [slope_def_module,smul_smul,mul_inv_cancel₀ hne,one_smul]
    have hGap : ‖f s - f t‖ ≤ |s-t| * C := by
      rw [← hEq,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    have hInv : |s-t|⁻¹ * |s-t| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hne)
    rw [slope_def_field,show e t = 0 by simp [e],sub_zero,Real.norm_eq_abs,div_eq_mul_inv,abs_mul,abs_inv]
    rw [abs_of_nonneg (sq_nonneg ‖f s - f t‖),mul_comm]
    calc
      _ ≤ |s-t|⁻¹ * (|s-t| * C) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hGap 2) (inv_nonneg.mpr (abs_nonneg _))
      _ = (|s-t|⁻¹ * |s-t|) * (C^2 * |s-t|) := by ring
      _ = _ := by rw [hInv,one_mul]
  let W : H →L[ℝ] ℝ := innerSL ℝ (f t)
  have hp : HasDerivAt (fun s => 2 * ⟪f t, f s⟫_ℝ + e s - ‖f t‖^2)
      (2 * ⟪f t, v⟫_ℝ) t := by
    simpa [W] using (((h.tested W).const_mul (2 : ℝ)).add he).sub_const (‖f t‖^2)
  refine hp.congr_of_eventuallyEq (.of_forall fun s => ?_)
  change ‖f s‖^2 = 2 * ⟪f t,f s⟫_ℝ + ‖f s - f t‖ ^ 2 - ‖f t‖^2
  rw [norm_sub_sq_real, real_inner_comm (f s) (f t)]
  ring

end QG.Scalar.Geometry.Dirichlet
