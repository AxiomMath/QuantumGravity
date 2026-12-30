import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier
import QG.Boson.Removal.Modes

/-! Lebesgue total momentum and relative momentum for the actual pair measure. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

abbrev RegularPairFibre := Space3 × Spins 2

def regularPairFibreMeasure : Measure RegularPairFibre := volume.prod Measure.count

instance : SigmaFinite regularPairFibreMeasure := by
  unfold regularPairFibreMeasure
  infer_instance

private def regularPairShear : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.2 + z.1, z.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
  measurable_invFun := (measurable_snd.add measurable_fst).prodMk measurable_fst

/-- The removed total momentum is the sum of the two Cartesian wave vectors. -/
def regularPairChart : Space3 × RegularPairFibre ≃ᵐ Modes 2 :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((regularPairShear.trans MeasurableEquiv.finTwoArrow.symm).prodCongr
      (MeasurableEquiv.refl _))

theorem regularPairChart_preserving :
    MeasurePreserving regularPairChart (volume.prod regularPairFibreMeasure) (dm 2) := by
  let m : Measure Space3 := volume
  let ν : Measure (Spins 2) := Measure.count
  have hS : MeasurePreserving regularPairShear (m.prod m) (m.prod m) := by
    exact Measure.measurePreserving_swap.comp (measurePreserving_sub_prod m m)
  exact (((volume_preserving_finTwoArrow Space3).symm
    (MeasurableEquiv.finTwoArrow : (Fin 2 → Space3) ≃ᵐ Space3 × Space3)).comp hS).prod
    (MeasurePreserving.id ν) |>.comp
    ((measurePreserving_prodAssoc m m ν).symm MeasurableEquiv.prodAssoc)

theorem regularPairChart_apply (P : Space3) (z : RegularPairFibre) :
    regularPairChart (P, z) = (![z.1, P - z.1], z.2) := rfl

theorem regularPairChart_total (z : Space3 × RegularPairFibre) :
    (regularPairChart z).1 0 + (regularPairChart z).1 1 = z.1 := by
  rcases z with ⟨P, k, p⟩
  rw [regularPairChart_apply]
  change k + (P - k) = P
  abel

/-- The actual translated kernel with the two removed wave vectors summed only
in the translation phase. -/
def regularPairPosition (K u : Modes 2 → ℂ) (y : Space3) : ℂ :=
  ∫ a, cis (-⟪a.1 0 + a.1 1, y⟫_ℝ) * (K a * u a) ∂dm 2

private theorem regularPairPhase_measurable {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) : Measurable fun x => cis (f x) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf))

/-- Spatial norm estimate for one surviving coordinate. The fibre constant is
uniform in total momentum and excludes any occupation factor. -/
theorem regularPairPosition_sq {K u : Modes 2 → ℂ}
    (hK : MemLp K 2 (dm 2)) (hu : MemLp u 2 (dm 2)) {C : ℝ} (hC : 0 ≤ C)
    (hKrow : ∀ᵐ P ∂volume, MemLp (fun z => K (regularPairChart (P, z))) 2
      regularPairFibreMeasure ∧
      (∫ z, ‖K (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2) :
    MemLp (regularPairPosition K u) 2 volume ∧
      (∫ y, ‖regularPairPosition K u y‖ ^ 2) ≤
        (2 * Real.pi) ^ 3 * C ^ 2 * ∫ a, ‖u a‖ ^ 2 ∂dm 2 := by
  let K' : Space3 × RegularPairFibre → ℂ := K ∘ regularPairChart
  let u' : Space3 × RegularPairFibre → ℂ := u ∘ regularPairChart
  let f (P : Space3) := ∫ z, K' (P, z) * u' (P, z) ∂regularPairFibreMeasure
  have hK' := hK.comp_measurePreserving regularPairChart_preserving
  have hu' := hu.comp_measurePreserving regularPairChart_preserving
  have hI : Integrable (fun z => K' z * u' z) (volume.prod regularPairFibreMeasure) :=
    hK'.integrable_mul hu'
  have hf₁ : Integrable f := hI.integral_prod_left
  have hf₂ := regularPairFibre_contract hK'.aestronglyMeasurable hu' hC hKrow
  have he : regularPairPosition K u = regularRemovedFourier f := by
    ext y
    let G (a : Modes 2) := cis (-⟪a.1 0 + a.1 1, y⟫_ℝ) * (K a * u a)
    change (∫ a, G a ∂dm 2) = _
    rw [← regularPairChart_preserving.integral_comp' G, regularRemovedFourier]
    have hφ : Measurable (fun P : Space3 => cis (-⟪P, y⟫_ℝ)) :=
      regularPairPhase_measurable (measurable_id.inner measurable_const).neg
    have hcomp : G ∘ regularPairChart =
        fun z => cis (-⟪z.1, y⟫_ℝ) * (K' z * u' z) := by
      funext z
      simp only [Function.comp_apply, G, regularPairChart_total, K', u']
    change (∫ z, (G ∘ regularPairChart) z ∂volume.prod regularPairFibreMeasure) = _
    rw [hcomp]
    have hph : Integrable (fun z : Space3 × RegularPairFibre =>
        cis (-⟪z.1, y⟫_ℝ) * (K' z * u' z)) (volume.prod regularPairFibreMeasure) := by
      refine hI.norm.mono' ((hφ.comp measurable_fst).aestronglyMeasurable.mul hI.1) ?_
      exact ae_of_all _ fun z => by
        change ‖cis (-⟪z.1, y⟫_ℝ) * (K' z * u' z)‖ ≤ ‖K' z * u' z‖
        rw [norm_mul, show ‖cis (-⟪z.1, y⟫_ℝ)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,
          one_mul]
    rw [integral_prod _ hph]
    simp only [f, integral_const_mul]
  rw [he]
  have h := regularRemovedFourier_plancherel hf₁ hf₂.1
  refine ⟨h.1, ?_⟩
  rw [h.2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← regularPairChart_preserving.integral_comp' (fun a => ‖u a‖ ^ 2)]
  exact hf₂.2

end QG.Scalar.Fields
