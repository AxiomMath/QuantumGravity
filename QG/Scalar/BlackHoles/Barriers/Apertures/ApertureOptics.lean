import QG.Canonical.BlackHoles.Aperture
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The increasing aperture coordinate preserves the two-port wave norm. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH (Barrier Schedule Tag Wave M K last)
open QG.Canonical.Aperture
open scoped Topology

namespace QG.Scalar.Barriers

variable {F : Barrier} {E : Family F} {s : Schedule} {b : Travel E s} {l : Tag}

theorem aperture_coordinate_eq_of_notMem_support (y : Optics b l) (U v : ℝ)
    (hv : U - v ∉ tsupport y.shut) : y.coordinate U v = v := by
  simp only [Optics.coordinate, image_eq_zero_of_notMem_tsupport hv, zero_mul, sub_zero]

theorem aperture_coordinate_surjective (y : Optics b l) {U : ℝ}
    (h : Continuous (y.coordinate U)) : Function.Surjective (y.coordinate U) := by
  intro t
  let a := min (t - 1) (U - (M l)^(5/2:ℝ) - 1)
  let z := max (t + 1) (U - K l / 8 + 1)
  have ha : a ≤ t := (min_le_left _ _).trans (by linarith)
  have hz : t ≤ z := (by linarith : t ≤ t + 1).trans (le_max_left _ _)
  have ha' : y.coordinate U a = a := by
    apply aperture_coordinate_eq_of_notMem_support
    intro hmem
    have hu := (y.window.1 hmem).2
    have ha₁ : a ≤ U - (M l)^(5/2:ℝ) - 1 := min_le_right _ _
    linarith
  have hz' : y.coordinate U z = z := by
    apply aperture_coordinate_eq_of_notMem_support
    intro hmem
    have hlo := (y.window.1 hmem).1
    have hz₁ : U - K l / 8 + 1 ≤ z := le_max_right _ _
    linarith
  have ht : t ∈ Icc (y.coordinate U a) (y.coordinate U z) := by
    rw [ha', hz']
    exact ⟨ha, hz⟩
  obtain ⟨v, _, hvt⟩ := intermediate_value_Icc (ha.trans hz) h.continuousOn ht
  exact ⟨v, hvt⟩

theorem aperture_optics_norm (y : Optics b l) {U v : ℝ} (g : Wave)
    (hp : 0 ≤ deriv (y.coordinate U) v) :
    ‖(optics y U g v).1‖^2 + ‖(optics y U g v).2‖^2 =
      deriv (y.coordinate U) v * ‖g (y.coordinate U v)‖^2 := by
  let A := y.stage (U-v) * Real.arctan (y.η (U/(M l)^(3/2:ℝ)) * Real.sqrt (lossRate b l U v))
  let a := Real.sqrt (deriv (y.coordinate U) v) • g (y.coordinate U v)
  change ‖Real.cos A • a‖^2 + ‖Real.sin A • a‖^2 = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← add_mul, Real.cos_sq_add_sin_sq,
    one_mul, a, Real.sq_sqrt hp]

theorem aperture_lossless_of_positive (y : Optics b l)
    (hp : ∀ U ∈ Icc (0 : ℝ) (last l + 2), ∀ v, 0 < deriv (y.coordinate U) v) :
    lossless y := by
  intro U hU
  have hpos := hp U hU
  refine ⟨hpos, ?_⟩
  intro g _hg
  have hdiff (v : ℝ) : DifferentiableAt ℝ (y.coordinate U) v :=
    differentiableAt_of_deriv_ne_zero (hpos v).ne'
  have hcont : Continuous (y.coordinate U) := continuous_iff_continuousAt.mpr
    (fun v => (hdiff v).continuousAt)
  have hsurj := aperture_coordinate_surjective y hcont
  have hmono := (strictMono_of_deriv_pos hpos).monotone
  have hsubst := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := univ) MeasurableSet.univ (fun v _ => (hdiff v).hasDerivAt.hasDerivWithinAt)
      (hmono.monotoneOn univ) (fun v => ‖g v‖^2)
  rw [image_univ, hsurj.range_eq, setIntegral_univ, setIntegral_univ] at hsubst
  rw [hsubst]
  exact integral_congr_ae (Eventually.of_forall (fun v => aperture_optics_norm y g (hpos v).le))

end QG.Scalar.Barriers
