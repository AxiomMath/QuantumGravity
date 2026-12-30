import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickFock
import QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge

/-! The ordered products in the actual normalized joint charge
resolution and their scalar mixed-moment symbols. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace BigOperators

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Geometry.Gauge
open private continuous_chargeCoord from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
open private real_integrable_of_graph from QG.Scalar.Fields.Returns.Closing.LargeReturnMoments

/-- The scalar symbol for an ordered product of normalized coordinates. -/
def chargeWord (xs : List Index) (p : Four) : ℝ := (xs.map (at4 p)).prod

private theorem continuous_chargeWord (xs : List Index) : Continuous (chargeWord xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons i rest ih => exact (continuous_chargeCoord i).mul ih

/-- The maximal Stone realization of a normalized charge coordinate
is the marginal of the original joint resolution. -/
def chargeCoordinateSpectrum {H : Hilbert} (A : Spectral H Four) {T : Four → Four}
    (hT : Measurable T) (i : Index) : Spectrum H :=
  (marginal A ((continuous_chargeCoord i).measurable.comp hT)).spectral

private theorem chargeCoordinateGraph {H : Hilbert} (A : Spectral H Four) {T : Four → Four}
    (hT : Measurable T) (i : Index) (v z : H.E) :
    Graph (chargeCoordinateSpectrum A hT i).operator v z ↔
      Graph (A.mult fun p => (at4 (T p) i : ℂ)) v z := by
  have hMeas := (continuous_chargeCoord i).measurable.comp hT
  rw [chargeCoordinateSpectrum,Spectrum.operator]
  exact marginalGraph A hMeas Complex.continuous_ofReal.measurable v z

/-- A full ordered graph chain in the actual charge resolution gives
the maximal product graph and its law diagonal. -/
theorem chargeWordGraph_of_ordered {H : Hilbert} (A : Spectral H Four)
    {T : Four → Four} (hT : Measurable T) {v z : H.E} (xs : List Index)
    (h : fieldGraphs (chargeCoordinateSpectrum A hT) v xs z) :
    Graph (A.mult fun p => ((chargeWord xs (T p) : ℝ) : ℂ)) v z := by
  induction xs generalizing z with
  | nil =>
    have hz : z = v := h
    subst z
    exact graphOne A v
  | cons i rest ih =>
    obtain ⟨y,hy,hyz⟩ := h
    have hp := ih hy
    have hq := (chargeCoordinateGraph A hT i y z).mp hyz
    have hRest := (Complex.continuous_ofReal.measurable.comp (continuous_chargeWord rest).measurable).comp hT
    have hCoord := (Complex.continuous_ofReal.measurable.comp (continuous_chargeCoord i).measurable).comp hT
    let f (p : Four) : ℂ := at4 (T p) i
    let g (p : Four) : ℂ := chargeWord rest (T p)
    have hEq : (fun p => (chargeWord (i::rest) (T p) : ℂ)) = f * g := by
      funext p
      simp only [Pi.mul_apply,chargeWord,List.map_cons,List.prod_cons,Complex.ofReal_mul,f,g]
    rw [hEq]
    exact (graphProduct hRest hCoord hp).mp hq

theorem chargeWord_integral_of_ordered {H : Hilbert} (A : Spectral H Four)
    {T : Four → Four} (hT : Measurable T) {v z : H.E} (xs : List Index)
    (h : fieldGraphs (chargeCoordinateSpectrum A hT) v xs z) :
    Integrable (chargeWord xs) ((A.law v).map T) ∧
      ((∫ p, chargeWord xs p ∂(A.law v).map T : ℝ) : ℂ) = ⟪v,z⟫_ℂ := by
  have hg := chargeWordGraph_of_ordered A hT xs h
  let f := chargeWord xs
  have hf : Continuous f := continuous_chargeWord xs
  have hfT : Measurable (f ∘ T) := hf.measurable.comp hT
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable).mpr
    (real_integrable_of_graph A hfT hg),?_⟩
  rw [integral_map hT.aemeasurable hf.aestronglyMeasurable,← integral_complex_ofReal]
  exact (graphDiag A (Complex.continuous_ofReal.measurable.comp hfT) hg).symm

/-- An ordering of all factors in a specified mixed monomial. -/
def chargeMonomialWord (a : Index → ℕ) : List Index :=
  (List.ofFn fun i : Index => List.replicate (a i) i).flatten

theorem chargeWord_monomial (a : Index → ℕ) (p : Four) :
    chargeWord (chargeMonomialWord a) p = chargeMonomial a p := by
  unfold chargeWord chargeMonomialWord chargeMonomial
  simp only [List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply, List.map_replicate, List.prod_replicate]

end QG.Scalar.Dynamics.Radiation
