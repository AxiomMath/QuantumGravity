import QG.Scalar.Fields.Returns.Laws.MixedScalarFourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Signed Cartesian convolution for three real Schwartz tests. -/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Boson.Labels
open private transform_mul angularFactor angularScale angularScale_pos
  from QG.Scalar.Fields.Returns.Laws.MixedScalarFourier

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem pulseFourier_integrable (f : Test) : Integrable (transform f) := by
  rw [← funext (transformSchwartz_apply f)]
  exact (transformSchwartz f).integrable

private theorem pulseFourier_continuous (f : Test) : Continuous (transform f) := by
  rw [← funext (transformSchwartz_apply f)]
  exact (transformSchwartz f).continuous

private theorem pulseFourier_plane_integrable (f g h : Test) :
    Integrable (fun z : Space3 × Space3 =>
      transform f z.1 * transform g z.2 * transform h (-z.1-z.2)) := by
  rw [Measure.volume_eq_prod]
  refine ((pulseFourier_integrable f).mul_prod (pulseFourier_integrable g)).mul_bdd
    (c := SchwartzMap.seminorm ℝ 0 0 (transformSchwartz h)) ((pulseFourier_continuous h).comp
      (continuous_fst.neg.sub continuous_snd)).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  rw [← transformSchwartz_apply h]
  exact (transformSchwartz h).norm_le_seminorm ℝ (-z.1-z.2)

private def pulseFourier_shear : (Space3 × Space3) ≃ᵐ (Space3 × Space3) where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.1 + z.2, z.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : Space3 × Space3 => (z.2, z.1 - z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Space3 × Space3 => (z.1 + z.2, z.1))
    fun_prop

private theorem pulseFourier_shear_preserving :
    MeasurePreserving pulseFourier_shear ((volume : Measure Space3).prod volume) (volume.prod volume) :=
  measurePreserving_prod_sub_swap _ _

private theorem pulseFourier_convolution (f g h : Test) :
    (∫ k : Space3, (∫ l : Space3, transform f l * transform g (k-l)) * transform h (-k)) =
      ∫ z : Space3 × Space3, transform f z.1 * transform g z.2 * transform h (-z.1-z.2) := by
  let μ : Measure Space3 := volume
  let P := fun z : Space3 × Space3 => transform f z.1 * transform g z.2 * transform h (-z.1-z.2)
  have hP : Integrable P (μ.prod μ) := by
    rw [← Measure.volume_eq_prod]
    exact pulseFourier_plane_integrable f g h
  have hPc := pulseFourier_shear_preserving.integrable_comp_of_integrable hP
  calc
    _ = ∫ k : Space3, ∫ l : Space3, P (pulseFourier_shear (k,l)) := by
      apply integral_congr_ae
      refine ae_of_all _ fun k => ?_
      dsimp only
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine ae_of_all _ fun l => ?_
      have hk : -l - (k-l) = -k := by abel
      change _ = transform f l * transform g (k-l) * transform h (-l-(k-l))
      rw [hk]
    _ = ∫ z, P (pulseFourier_shear z) ∂μ.prod μ := (integral_prod _ hPc).symm
    _ = _ := by rw [pulseFourier_shear_preserving.integral_comp' P, Measure.volume_eq_prod]

/-- Fourier transformation of the spatial product places the three factors
on the plane of zero total momentum, in angular momentum coordinates. -/
theorem pulseFourier_triple (f g h : Test) :
    Integrable (fun x : Space3 => f x * g x * h x) ∧
      Integrable (fun z : Space3 × Space3 =>
        transform f z.1 * transform g z.2 * transform h (-z.1-z.2)) ∧
      ((∫ x : Space3, f x * g x * h x : ℝ) : ℂ) =
        (((2 * Real.pi)^(-3/2 : ℝ) : ℝ) : ℂ) *
          ∫ z : Space3 × Space3, transform f z.1 * transform g z.2 * transform h (-z.1-z.2) := by
  let A : ℂ := angularFactor
  let j := multiplyTest (multiplyTest f g) h
  have hj : Integrable (fun x : Space3 => f x * g x * h x) := by
    have hEval : (j : Space3 → ℝ) = fun x => f x * g x * h x := by
      funext x
      simp only [j, multiplyTest_apply]
    rw [← hEval]
    exact j.integrable
  refine ⟨hj, pulseFourier_plane_integrable f g h, ?_⟩
  have hA : A ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos angularScale_pos _).ne'
  have hZero : transform j 0 = A * ((∫ x : Space3, f x * g x * h x : ℝ) : ℂ) := by
    simp only [transform, A, angularFactor, angularScale, inner_zero_left, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_mul, j, multiplyTest_apply, integral_complex_ofReal]
  have hConv : transform j 0 = A * (A *
      ∫ z : Space3 × Space3, transform f z.1 * transform g z.2 * transform h (-z.1-z.2)) := by
    simp only [j, transform_mul, zero_sub]
    rw [← pulseFourier_convolution]
    congr 1
    calc
      _ = ∫ k : Space3,
          A * ((∫ l : Space3, transform f l * transform g (k-l)) * transform h (-k)) := by
        apply integral_congr_ae
        exact ae_of_all _ fun k => mul_assoc _ _ _
      _ = _ := integral_const_mul _ _
  exact mul_left_cancel₀ hA (hZero.symm.trans hConv)

end QG.Scalar.Dynamics.Radiation
