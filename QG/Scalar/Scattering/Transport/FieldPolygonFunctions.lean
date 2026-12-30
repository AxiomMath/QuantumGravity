import QG.Scalar.Scattering.Transport.FieldPolygonMeasure
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonJointWave

/-! A.e. measurable factors in the actual ordered physical row equation. -/

noncomputable section

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalPolygonRead QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonJointWave
open private laboratoryWeight_aemeasurable from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    (A : Canonical.PolygonView.Chart s μ shape) {c : Constants} {x : Realized c}
    (odd : Bool) (n : ℕ)

def fieldPolygonWeight (c : Constants) (τ : Fin 16 → Axis × Axis) (a : Row) : ℂ :=
  (A.factor c odd n a : ℂ)⁻¹ * A.profile odd a τ

variable [SigmaFinite μ]

theorem fieldPolygon_insert_qmp (c : Constants)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    Measure.QuasiMeasurePreserving
      (fun z : Row × Shell n => insertMomenta c odd (A.momenta z.1) z.2)
      (rowProduct A odd n) volume := by
  have hm : Measurable (fun z : Row × Shell n => insertMomenta c odd (A.momenta z.1) z.2) :=
    (ordered_sampling c odd n univ).measurable.comp
    (((show Measurable A.momenta from (A.measurable odd).2.2).comp measurable_fst).prodMk
      measurable_snd)
  refine ⟨hm, ?_⟩
  have hp := fieldPolygonPack_preserving A odd n
  rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  exact (fieldPolygonMap_class A c odd n hJ).1.trans (absolutelyContinuous_of_le restrict_le_self)

omit [SigmaFinite μ] in
theorem fieldPolygonWeight_aemeasurable (c : Constants)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hPole : ∀ j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd))) (τ : Fin 16 → Axis × Axis) :
    AEMeasurable (fun z : Row × Shell n => fieldPolygonWeight A odd n c τ z.1)
      (rowProduct A odd n) := by
  have hw := laboratoryWeight_aemeasurable A c odd n hJ
  have hf : AEMeasurable (fun z : Row × Shell n => A.factor c odd n z.1)
      (rowProduct A odd n) := by
    have hD : ∀ᵐ z ∂(rowProduct A odd n), z.1 ∈ A.domain odd :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (A.measurableDomain odd))
    exact (aemeasurable_const.mul (Real.continuous_sqrt.measurable.comp_aemeasurable
      hw.ennreal_toReal)).congr (hD.mono fun z hz => (polygon_factor_eq A c odd n hz).symm)
  have hp := (profile_aemeasurable A odd hPole τ).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Shell n))))
  exact (Complex.continuous_ofReal.measurable.comp_aemeasurable hf).inv.mul
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hp)

end QG.Scalar.Scattering
