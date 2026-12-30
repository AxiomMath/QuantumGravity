import QG.Scalar.Dynamics.Radiation.Counting.ConeFields
import QG.Scalar.Geometry.Dirichlet.Weighted

/-! The cone fields on the weighted Einstein solution. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical
open QG.Canonical.BH.RegularFlow (coordinates)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem cone_weighted_fields {c : Constants} {z : Label} {p : Auxiliary 2}
    (hp : realizeAux p = weightedLift c z) :
    let q : FieldInput := (coordinates 2 (energyData c z), p)
    coneMetric c q = metric c z (einsteinSolve c z) ∧
    ∀ᵐ x ∂volume, coneMomentum c q x = piTensor c z (einsteinSolve c z) x ∧
      conePi c q x = z.2.2 x ∧ ∀ i : Axis, coneGrad c q i x = partialD z.1.2 i x := by
  let q : FieldInput := (coordinates 2 (energyData c z), p)
  have hy : SmoothEnergy (energyData c z) := Canonical.CarrierLabels.smoothLabels c z
  have hPot : Energy.potentials (realizeAux p) = einsteinSolve c z := by
    simp only [hp, weightedLift, (einstein_bounds c).solution, Energy.potentials, Energy.aux]
  change coneMetric c q = metric c z (einsteinSolve c z) ∧
    ∀ᵐ x ∂volume, coneMomentum c q x = piTensor c z (einsteinSolve c z) x ∧
      conePi c q x = z.2.2 x ∧ ∀ i : Axis, coneGrad c q i x = partialD z.1.2 i x
  constructor
  · funext x
    change (fieldValues c (coordinates 2 (energyData c z), p) x).metric = _
    rw [fieldValues_eq_baseDensityValues c hy p x]
    change (Energy.data (energyData c z)).metric c (Energy.potentials (realizeAux p)) x = _
    rw [Energy.data_energyData, hPot]
    rfl
  · have hRates : ∀ᵐ x ∂volume, ∀ r : RateIndex,
        rateValue (fieldRate c r q) x =
          (densityRates c (fields z) (einsteinSolve c z) (Energy.multipliers (realizeAux p)) x).entry r := by
      refine ae_all_iff.mpr fun r => ?_
      simpa only [q, baseDensityRates, Energy.data_energyData, hPot, EventuallyEq] using
        fieldRate_ae c hy p r
    filter_upwards [hRates] with x hx
    refine ⟨?_, hx (.inr (.inr (.inl ()))), fun i => hx (.inr (.inr (.inr (.inl i))))⟩
    apply Matrix.ext
    intro i j
    exact hx (.inr (.inl (i, j)))

end QG.Scalar.Dynamics.Radiation
