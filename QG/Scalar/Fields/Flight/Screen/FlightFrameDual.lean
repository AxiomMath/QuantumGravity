import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

/-! Symmetry of the reflected angular convolution pairing. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open QG.ScalarModel
open QG.Scalar.Geometry (FourierLp radialAngularProductSpectrum radialAngularFactor)

set_option autoImplicit false

theorem flight_frame_dual {d : Space3 → ℂ} (hd : Measurable d) (hi : Integrable d)
    (u v : FourierLp) :
    let C := fun (f : FourierLp) => radialAngularProductSpectrum d (fun k => conj (f (-k)))
    (∫ k, conj (C u k) * v k) = ∫ k, conj (C v k) * u k := by
  intro C
  let μ : Measure Space3 := volume
  let K (a b : FourierLp) (q k : Space3) := conj (d q) * (a (q - k) * b k)
  have hInt (a b : FourierLp) : Integrable (Function.uncurry (K a b)) (μ.prod μ) := by
    have hMeas : Measurable (Function.uncurry (K a b)) :=
      (Complex.continuous_conj.measurable.comp (hd.comp measurable_fst)).mul
        (((Lp.stronglyMeasurable a).measurable.comp (measurable_fst.sub measurable_snd)).mul
          ((Lp.stronglyMeasurable b).measurable.comp measurable_snd))
    have hShift (q : Space3) : MemLp (fun k => a (q - k)) 2 μ :=
      (Lp.memLp a).comp_measurePreserving (μ.measurePreserving_sub_left q)
    let B := Real.sqrt (∫ k, ‖a k‖ ^ 2 ∂μ) * Real.sqrt (∫ k, ‖b k‖ ^ 2 ∂μ)
    have hCauchy (q : Space3) : (∫ k, ‖a (q - k)‖ * ‖b k‖ ∂μ) ≤ B := by
      have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (show MemLp (fun k => a (q - k)) (ENNReal.ofReal 2) μ by simpa using hShift q)
        (show MemLp b (ENNReal.ofReal 2) μ by simpa using Lp.memLp b)
      simpa only [B, Real.rpow_two, ← Real.sqrt_eq_rpow,
        integral_sub_left_eq_self (fun k => ‖a k‖ ^ 2) μ q] using h
    refine (integrable_prod_iff hMeas.aestronglyMeasurable).2 ⟨ae_of_all _ ?_, ?_⟩
    · intro q
      change Integrable (fun k => conj (d q) * (a (q - k) * b k)) μ
      exact ((hShift q).integrable_mul (Lp.memLp b)).const_mul (conj (d q))
    · refine (hi.norm.mul_const B).mono' hMeas.aestronglyMeasurable.norm.integral_prod_right'
        (ae_of_all _ fun q => ?_)
      change ‖∫ k, ‖K a b q k‖ ∂μ‖ ≤ ‖d q‖ * B
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [K, norm_mul, Complex.norm_conj, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hCauchy q) (norm_nonneg _)
  have hExpand (a b : FourierLp) :
      (∫ k, conj (C a k) * b k) =
        (radialAngularFactor : ℂ) * ∫ k, ∫ q, K a b q k := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change conj ((radialAngularFactor : ℂ) * (∫ q, d q * conj (a (-(k - q))))) * b k =
      (radialAngularFactor : ℂ) * ∫ q, K a b q k
    rw [map_mul, Complex.conj_ofReal, ← integral_conj, mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [K, map_mul, starRingEnd_self_apply, neg_sub, mul_assoc]
  have hSwap (a b : FourierLp) :
      (∫ k, ∫ q, K a b q k) = ∫ q, ∫ k, K a b q k :=
    (integral_integral_swap (hInt a b)).symm
  rw [hExpand u v, hExpand v u, hSwap u v, hSwap v u]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change (∫ k, K u v q k ∂μ) = ∫ k, K v u q k ∂μ
  rw [← integral_sub_left_eq_self (fun k => K v u q k) μ q]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [K, sub_sub_cancel, mul_comm (u (q - k)) (v k)]

end QG.Scalar.Fields
