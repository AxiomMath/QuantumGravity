import QG.Scalar.Geometry.Dirichlet.FieldFinite
import QG.Scalar.Geometry.Dirichlet.FieldResidual

/-! The constant part of a rate coefficient at spatial infinity
is exactly its flat value for every strong input near the origin. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open private rateEntry_continuousAt from QG.Scalar.Geometry.Dirichlet.FieldFinite

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem field_values_at_infinity (c : Constants) (z : FieldInput) :
    Tendsto (fun x => (fieldValues c z x).coords)
      (Bornology.cobounded Space3) (𝓝 (fieldValues c 0 0).coords) := by
  simp only [DensityValues.coords, fieldValues, map_zero, add_zero]
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)
    ((scalarValue_tendsto (lapseInput z)).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => scalarValue_tendsto (shiftInput i z)))
  simpa only [add_zero, Matrix.of_apply] using
    (scalarValue_tendsto (metricInput c i j z)).const_add (kr i j)

/-- Subtraction of the vacuum coefficient leaves a decaying scalar
in the strong chart, with no spatially constant remainder. -/
theorem newton_flat_coefficient (c : Constants) (i j : RateIndex) :
    ∃ U : FieldInput → ScalarCompletion 2, AnalyticAt ℝ U 0 ∧ U 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ x, rateEntry c (fieldValues c z x) i j =
        rateEntry c flatValues i j + scalarValue x (U z) := by
  obtain ⟨d,U,_,hU,hU₀,rep⟩ := fieldRateCoefficient c i j
  refine ⟨U,hU,hU₀,?_⟩
  filter_upwards [rep] with z hz
  have hcont := rateEntry_continuousAt c i j (Z := (fieldValues c 0 0).coords)
    (fieldValues_origin_det c)
  have hlim : Tendsto (fun x => rateEntry c (fieldValues c z x) i j)
      (Bornology.cobounded Space3) (𝓝 (rateEntry c (fieldValues c 0 0) i j)) :=
    hcont.tendsto.comp (field_values_at_infinity c z)
  rw [fieldValues_zero] at hlim
  have hval : Tendsto (fun x => rateEntry c (fieldValues c z x) i j)
      (Bornology.cobounded Space3) (𝓝 (d z)) := by
    have h := (scalarValue_tendsto (U z)).const_add (d z)
    rw [add_zero] at h
    exact h.congr' (Eventually.of_forall fun x => (hz x).symm)
  intro x
  rw [hz x, tendsto_nhds_unique hval hlim]

end QG.Scalar.Laboratory
