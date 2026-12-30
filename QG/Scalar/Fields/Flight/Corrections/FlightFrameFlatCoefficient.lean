import QG.Scalar.Geometry.Dirichlet.FieldResidual

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

theorem flight_frame_flat_coefficient (c : Constants) (F : DensityValues → ℝ)
    (hF : ContinuousAt (fun z => F (DensityValues.ofCoords z)) flatValues.coords)
    (h : Coefficient (fun z x => F (fieldValues c z x))) :
    ∃ u : FieldInput → ScalarCompletion 2, AnalyticAt ℝ u 0 ∧ u 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ x, F (fieldValues c z x) = F flatValues + scalarValue x (u z) := by
  have hMetric (z : FieldInput) :
      Tendsto (fun x => (fieldValues c z x).metric) (Bornology.cobounded Space3)
        (𝓝 flatValues.metric) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hEntry := (tendsto_const_nhds (x := kr i j)).add
      (scalarValue_tendsto (metricInput c i j z))
    simpa only [fieldValues, flatValues, Matrix.of_apply, Matrix.one_apply, kr, add_zero]
      using hEntry
  have hCoords (z : FieldInput) :
      Tendsto (fun x => (fieldValues c z x).coords) (Bornology.cobounded Space3)
        (𝓝 flatValues.coords) :=
    (hMetric z).prodMk_nhds ((scalarValue_tendsto (lapseInput z)).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => scalarValue_tendsto (shiftInput i z)))
  have hOfCoords (H : DensityValues) : DensityValues.ofCoords H.coords = H := by
    cases H
    rfl
  obtain ⟨a, u, _, hu, hZero, hRead⟩ := h
  refine ⟨u, hu, hZero, hRead.mono fun z hz => ?_⟩
  have hFlat : Tendsto (fun x => F (fieldValues c z x)) (Bornology.cobounded Space3)
      (𝓝 (F flatValues)) := by
    simpa only [Function.comp_def, hOfCoords] using hF.tendsto.comp (hCoords z)
  have hWitness : Tendsto (fun x => F (fieldValues c z x)) (Bornology.cobounded Space3)
      (𝓝 (a z)) := by
    have hLimit := (tendsto_const_nhds (x := a z)).add (scalarValue_tendsto (u z))
    rw [add_zero] at hLimit
    exact hLimit.congr' (.of_forall fun x => (hz x).symm)
  have he := tendsto_nhds_unique hWitness hFlat
  intro x
  exact (hz x).trans (congrArg (· + scalarValue x (u z)) he)

end QG.Scalar.Fields
