import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! A uniform integrable majorant from integrated bounds on a logarithmic ray. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

/-- A bound on the slice integrals of a family and its fibrewise derivative gives
a single integrable majorant on the whole half-line. The integral bound on the
majorant depends only on the endpoint, the polynomial degree, and the slice
bound constant. -/
theorem late_log_majorant (X : ℝ) (hX : X ≤ 0) (k : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) [SFinite ν]
        (F G : ℝ → α → ℂ),
        Measurable (Function.uncurry F) →
        Measurable (Function.uncurry G) →
        (∀ᵐ w ∂ν, ∀ x ≤ X, HasDerivAt (fun y => F y w) (G x w) x) →
        (∀ x ≤ X, (∫⁻ w, ‖F x w‖ₑ ∂ν) ≤
          ENNReal.ofReal (C * (Real.exp x * (1 + |x|)^k))) →
        (∀ x ≤ X, (∫⁻ w, ‖G x w‖ₑ ∂ν) ≤
          ENNReal.ofReal (C * (Real.exp x * (1 + |x|)^k))) →
        ∃ g : α → ℝ, Integrable g ν ∧ (∫ w, g w ∂ν) ≤ K ∧
          ∀ᵐ w ∂ν, 0 ≤ g w ∧ ∀ x ≤ X, ‖F x w‖ ≤ g w := by
  let μ := (volume : Measure ℝ).restrict (Iic X)
  let B : ℝ := C * 2^k * (k.factorial : ℝ) * Real.exp (1 / 2)
  let E (t : ℝ) : ℝ := B * Real.exp ((1 / 2) * t)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hE (t : ℝ) : 0 ≤ E t := mul_nonneg hB (Real.exp_nonneg _)
  have hEInt : Integrable E μ :=
    (integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) X).const_mul B
  have hEnvelope (x : ℝ) (hx : x ≤ X) :
      C * (Real.exp x * (1 + |x|)^k) ≤ E x := by
    have hx0 : x ≤ 0 := hx.trans hX
    let t : ℝ := (1 - x) / 2
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have habs : 1 + |x| = 2 * t := by rw [abs_of_nonpos hx0]; dsimp [t]; ring
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hpow : t^k ≤ Real.exp t * (k.factorial : ℝ) :=
      (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp t ht k)
    have hexp : Real.exp x * Real.exp t =
        Real.exp (1 / 2) * Real.exp ((1 / 2) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [t]
      ring
    calc
      C * (Real.exp x * (1 + |x|)^k) = (C * Real.exp x * 2^k) * t^k := by
        rw [habs, mul_pow]
        ring
      _ ≤ (C * Real.exp x * 2^k) * (Real.exp t * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C * 2^k * (k.factorial : ℝ) * (Real.exp x * Real.exp t) := by ring
      _ = E x := by rw [hexp]; simp only [E, B, mul_assoc]
  refine ⟨E X + ∫ t, E t ∂μ, add_nonneg (hE X) (integral_nonneg hE), ?_⟩
  intro α _ ν _ F G hFm hGm hDeriv hF hG
  have hSlice {f : α → ℂ} {x : ℝ} (hx : x ≤ X) (hm : Measurable f)
      (hf : (∫⁻ w, ‖f w‖ₑ ∂ν) ≤ ENNReal.ofReal (C * (Real.exp x * (1 + |x|)^k))) :
      Integrable f ν ∧ (∫ w, ‖f w‖ ∂ν) ≤ E x := by
    have hb := hf.trans (ENNReal.ofReal_le_ofReal (hEnvelope x hx))
    refine ⟨⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal (hE x)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  obtain ⟨hFInt, hFBound⟩ := hSlice le_rfl hFm.of_uncurry_left (hF X le_rfl)
  have hGOn : ∀ᵐ t ∂μ, t ≤ X :=
    ae_restrict_mem measurableSet_Iic
  have hGASM : AEStronglyMeasurable (Function.uncurry G) (μ.prod ν) :=
    hGm.aestronglyMeasurable
  have hGMarginal (t : ℝ) : 0 ≤ ∫ w, ‖G t w‖ ∂ν :=
    integral_nonneg fun _ => norm_nonneg _
  have hGMarginalBound : ∀ᵐ t ∂μ, (∫ w, ‖G t w‖ ∂ν) ≤ E t :=
    hGOn.mono fun t ht => (hSlice ht hGm.of_uncurry_left (hG t ht)).2
  have hGMarginalInt : Integrable (fun t => ∫ w, ‖G t w‖ ∂ν) μ := by
    refine hEInt.mono' hGASM.norm.integral_prod_right' ?_
    exact hGMarginalBound.mono fun t ht => by
      rwa [Real.norm_of_nonneg (hGMarginal t)]
  have hGProd : Integrable (Function.uncurry G) (μ.prod ν) :=
    (integrable_prod_iff hGASM).mpr
      ⟨hGOn.mono fun t ht => (hSlice ht hGm.of_uncurry_left (hG t ht)).1, hGMarginalInt⟩
  have hGFibreNorm : Integrable (fun w => ∫ t, ‖G t w‖ ∂μ) ν :=
    hGProd.integral_norm_prod_right
  let g (w : α) : ℝ := ‖F X w‖ + ∫ t, ‖G t w‖ ∂μ
  refine ⟨g, hFInt.norm.add hGFibreNorm, ?_, ?_⟩
  · have hSwap :
        (∫ t, ∫ w, ‖G t w‖ ∂ν ∂μ) = ∫ w, ∫ t, ‖G t w‖ ∂μ ∂ν :=
      integral_integral_swap (f := fun t w => ‖G t w‖) hGProd.norm
    dsimp only [g]
    rw [integral_add hFInt.norm hGFibreNorm, ← hSwap]
    exact add_le_add hFBound (integral_mono_ae hGMarginalInt hEInt hGMarginalBound)
  · filter_upwards [hDeriv, hGProd.prod_left_ae] with w hw hGInt
    refine ⟨add_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _), ?_⟩
    intro x hx
    have hSub : Ioc x X ⊆ Iic X := fun _ ht => ht.2
    have hGOnRay : IntegrableOn (fun t => G t w) (Iic X) := hGInt
    have hGI : IntervalIntegrable (fun t => G t w) volume x X :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hGOnRay.mono_set hSub)
    have hFTC : (∫ t in x..X, G t w) = F X w - F x w := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => F y w) ?_ hGI
      intro t ht
      rw [uIcc_of_le hx] at ht
      exact hw t ht.2
    have hValue : F x w = F X w - (∫ t in x..X, G t w) := by
      rw [hFTC]
      abel
    calc
      ‖F x w‖ ≤ ‖F X w‖ + ‖∫ t in x..X, G t w‖ := by
        rw [hValue]
        exact norm_sub_le _ _
      _ ≤ ‖F X w‖ + ∫ t in Ioc x X, ‖G t w‖ := by
        apply add_le_add_right
        simpa only [uIoc_of_le hx] using
          (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun t => G t w)
            (a := x) (b := X) (μ := volume))
      _ ≤ g w := add_le_add_right
        (setIntegral_mono_set hGOnRay.norm (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall hSub)) _

end QG.Scalar.Scattering
