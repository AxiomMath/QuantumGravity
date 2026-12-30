import QG.Scalar.Geometry.Dirichlet.DensityCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidual

/-! The finite rate coefficients have analytic germs at the flat values. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian Dirichlet

def perturbValues (z : ValueCoordinates) : DensityValues :=
  ⟨1 + Matrix.of z.1, z.2.1, z.2.2⟩

@[simp] theorem perturbValues_zero : perturbValues 0 = flatValues := by
  change DensityValues.mk (1 + Matrix.of 0) 0 0 = DensityValues.mk 1 0 0
  rw [show Matrix.of (0 : Axis → Axis → ℝ) = 0 from rfl, add_zero]

private theorem perturbValues_family : ValueFamily (fun z _ => perturbValues z) := by
  let row (i : Axis) : (Axis → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let matrixRow (i : Axis) : (Axis → Axis → ℝ) →L[ℝ] (Axis → ℝ) := ContinuousLinearMap.proj i
  let metric : ValueCoordinates →L[ℝ] (Axis → Axis → ℝ) := ContinuousLinearMap.fst ℝ _ _
  let other : ValueCoordinates →L[ℝ] ℝ × (Axis → ℝ) := ContinuousLinearMap.snd ℝ _ _
  let lapse : ValueCoordinates →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (Axis → ℝ)).comp other
  let shift : ValueCoordinates →L[ℝ] (Axis → ℝ) := (ContinuousLinearMap.snd ℝ ℝ (Axis → ℝ)).comp other
  have h (i j : Axis) : AnalyticAt ℝ (fun z : ValueCoordinates => z.1 i j) 0 := by
    let L : ValueCoordinates →L[ℝ] ℝ := (row j).comp ((matrixRow i).comp metric)
    exact L.analyticAt _
  constructor
  · intro i j
    apply Coefficient.uniform
    change AnalyticAt ℝ (fun z : ValueCoordinates => (1 : Mat3) i j + z.1 i j) 0
    exact analyticAt_const.add (h i j)
  · exact Coefficient.uniform (lapse.analyticAt _)
  · intro i
    apply Coefficient.uniform
    exact ((row i).comp shift).analyticAt _

private theorem analyticAt_of_uniformCoefficient {f : ValueCoordinates → ℝ}
    (h : Coefficient (fun z _ => f z)) : AnalyticAt ℝ f 0 := by
  obtain ⟨a, b, ha, hb, _, he⟩ := h
  let L := scalarValue (0 : Space3)
  have hsum : AnalyticAt ℝ (fun z => a z + L (b z)) 0 := ha.add (L.analyticAt _ |>.comp hb)
  exact hsum.congr (he.mono fun z hz => (hz 0).symm)

theorem analyticAt_fluxCoefficient (c : Constants) (i j : RateIndex) :
    AnalyticAt ℝ (fun z => rateEntry c (perturbValues z) i j - rateEntry c flatValues i j) 0 := by
  have hdet : 0 < (perturbValues (0 : ValueCoordinates)).metric.det := by simp [flatValues]
  have h : Coefficient (fun z _ => rateEntry c (perturbValues z) i j) :=
    perturbValues_family.pair hdet c (rateBasis i) (rateBasis j)
  exact (analyticAt_of_uniformCoefficient h).sub analyticAt_const

theorem analyticAt_valueCoefficient (c : Constants) (l : AuxiliarySlot) (i j : RateIndex) :
    AnalyticAt ℝ (fun z => rateEntryVariation c (perturbValues z) l i j) 0 := by
  have hdet : 0 < (perturbValues (0 : ValueCoordinates)).metric.det := by simp [flatValues]
  exact analyticAt_of_uniformCoefficient (perturbValues_family.rateEntryVariation hdet (fun _ => rfl) c l i j)

abbrev ValueIndex := (Axis × Axis) ⊕ (Unit ⊕ Axis)

def valueCoordinateMap : (ValueIndex → ℝ) →L[ℝ] ValueCoordinates := by
  let read (i : ValueIndex) : (ValueIndex → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let metric := ContinuousLinearMap.pi fun (i : Axis) => ContinuousLinearMap.pi fun (j : Axis) =>
    read (.inl (i, j))
  let lapse := read (.inr (.inl ()))
  let shift := ContinuousLinearMap.pi fun (i : Axis) => read (.inr (.inr i))
  exact metric.prod (lapse.prod shift)

theorem analyticAt_indexedFluxCoefficient (c : Constants) (i j : RateIndex) :
    AnalyticAt ℝ (fun z => rateEntry c (perturbValues (valueCoordinateMap z)) i j - rateEntry c flatValues i j) 0 :=
  (analyticAt_fluxCoefficient c i j).comp_of_eq (valueCoordinateMap.analyticAt _) (map_zero valueCoordinateMap)

theorem analyticAt_indexedValueCoefficient (c : Constants) (l : AuxiliarySlot) (i j : RateIndex) :
    AnalyticAt ℝ (fun z => rateEntryVariation c (perturbValues (valueCoordinateMap z)) l i j) 0 :=
  (analyticAt_valueCoefficient c l i j).comp_of_eq (valueCoordinateMap.analyticAt _) (map_zero valueCoordinateMap)

end QG.Scalar.Geometry.AuxiliaryPrice
