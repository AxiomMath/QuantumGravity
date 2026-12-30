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

theorem flight_frame_root_coefficient (c : Constants) :
    let ψ := fun H : DensityValues => Real.sqrt (Real.sqrt (H.metric 0 0))
    let Inv := fun H : DensityValues => (ψ H)⁻¹
    let L := fun H : DensityValues => (1 + H.lapseCorrection)⁻¹
    ∀ F ∈ ({ψ, Inv, L} : Set (DensityValues → ℝ)),
      ContinuousAt (fun z => F (DensityValues.ofCoords z)) flatValues.coords ∧
      Coefficient (fun z x => F (fieldValues c z x)) := by
  intro ψ Inv L F hF
  have hMetric : Continuous (fun z : ValueCoordinates => (DensityValues.ofCoords z).metric 0 0) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_fst)
  have hRoot : ContinuousAt (fun z => ψ (DensityValues.ofCoords z)) flatValues.coords :=
    (Real.continuous_sqrt.comp (Real.continuous_sqrt.comp hMetric)).continuousAt
  have hLapse : ContinuousAt
      (fun z : ValueCoordinates => 1 + (DensityValues.ofCoords z).lapseCorrection)
      flatValues.coords :=
    (continuous_const.add continuous_snd.fst).continuousAt
  have hMetricPos : 0 < (fieldValues c 0 0).metric 0 0 := by
    rw [fieldValues_zero]
    change (0 : ℝ) < 1
    exact zero_lt_one
  have hRootCoeff : Coefficient (fun z x => ψ (fieldValues c z x)) :=
    (((fieldValueFamily c).metric 0 0).sqrt hMetricPos).sqrt (Real.sqrt_pos.2 hMetricPos)
  have hLapseCoeff : Coefficient (fun z x => 1 + (fieldValues c z x).lapseCorrection) :=
    (Coefficient.const 1).add (fieldValueFamily c).lapse
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF with rfl | rfl | rfl
  · exact ⟨hRoot, hRootCoeff⟩
  · refine ⟨hRoot.inv₀ ?_, hRootCoeff.inv ?_⟩
    · change Real.sqrt (Real.sqrt 1) ≠ 0
      simp
    · rw [fieldValues_zero]
      change Real.sqrt (Real.sqrt 1) ≠ 0
      simp
  · refine ⟨hLapse.inv₀ ?_, hLapseCoeff.inv ?_⟩
    · change (1 : ℝ) + 0 ≠ 0
      simp
    · rw [fieldValues_zero]
      change (1 : ℝ) + 0 ≠ 0
      simp

end QG.Scalar.Fields
