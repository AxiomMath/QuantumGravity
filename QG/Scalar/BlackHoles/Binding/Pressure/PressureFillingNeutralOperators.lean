import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter

/-! Bounded operators for the original Haar and momentum filters. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral MeasureTheory
open scoped Classical SchwartzMap

namespace QG.Scalar.Binding.PressureFillingNeutralOperators

open PressureFillingNeutralSpectral (rotation singlet momentumPVM)
open PressureFillingNeutralFilter (filterSymbol bodyMomentum filtered momentumRead filterSymbol_bb)
open private rotation_integrable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open private bumpFourier filterSymbol_eq from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter

variable {c : Constants} (x : Realized c)

private def singletLinear : x.H.E →ₗ[ℂ] x.H.E where
  toFun := singlet x
  map_add' u v := by
    simp only [singlet, map_add]
    exact integral_add (rotation_integrable x u) (rotation_integrable x v)
  map_smul' a u := by simp only [singlet, map_smul, integral_smul, RingHom.id_apply]

private theorem singletLinear_bound (u : x.H.E) : ‖singletLinear x u‖ ≤ 1 * ‖u‖ := by
  change ‖∫ g, rotation x g u ∂vacancySO3Haar‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [LinearIsometryEquiv.norm_map, integral_const, measureReal_def,
    vacancySO3Haar_univ, ENNReal.toReal_one, one_smul, one_mul]

/-- Normalized Haar averaging of the original unitary rotation representation. -/
def singletOp : Op x.H := (singletLinear x).mkContinuous 1 (singletLinear_bound x)

theorem singletOp_apply (v : x.H.E) : singletOp x v = singlet x v := rfl

theorem singletOp_norm_le : ‖singletOp x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (singletLinear_bound x)

/-- The same physical momentum filter, acting simultaneously on coefficient
superpositions. -/
def neutralOp (r A : ℝ) : Op x.H :=
  ((momentumPVM x).spectral.bounded (filterSymbol r A)).comp (singletOp x)

theorem neutralOp_apply (r A : ℝ) (v : x.H.E) : neutralOp x r A v = filtered x r A v := rfl

/-- The bounded graph reading paired with `neutralOp`; it applies to all
vectors of the physical coefficient space. -/
def momentumOp (r A : ℝ) (j : Axis) : Op x.H :=
  ((momentumPVM x).spectral.bounded (bodyMomentum A j * filterSymbol r A)).comp (singletOp x)

theorem momentumOp_apply (r A : ℝ) (j : Axis) (v : x.H.E) :
    momentumOp x r A j v = momentumRead x r A j v := rfl

/-- A single multiplier norm bound for every body scale. -/
def neutralBound {r : ℝ} (hr : 0 < r) : ℝ :=
  max 1 (SchwartzMap.seminorm ℂ 0 0 (bumpFourier hr))

theorem one_le_neutralBound {r : ℝ} (hr : 0 < r) : 1 ≤ neutralBound hr := le_max_left _ _

theorem neutralOp_norm_le {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ‖neutralOp x r A‖ ≤ neutralBound hr := by
  let N := (momentumPVM x).spectral.bounded (filterSymbol r A)
  have hN : ‖N‖ ≤ neutralBound hr := by
    apply boundedNorm _ (filterSymbol_bb hr A) (zero_le_one.trans (one_le_neutralBound hr))
    intro k
    rw [filterSymbol_eq hr]
    exact (SchwartzMap.norm_le_seminorm ℂ (bumpFourier hr) _).trans (le_max_right _ _)
  exact (ContinuousLinearMap.opNorm_comp_le N (singletOp x)).trans (by
    simpa only [mul_one] using mul_le_mul hN (singletOp_norm_le x) (norm_nonneg _)
      (zero_le_one.trans (one_le_neutralBound hr)))

end QG.Scalar.Binding.PressureFillingNeutralOperators
