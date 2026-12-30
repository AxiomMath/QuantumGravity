import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreSections

/-! The full completed momentum condition on the unmodified age sections. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.Scalar.Microscopic.ReleasedClockResolution (completedMomentum_iff_literalCentreMomentum literalCentreMomentum)
open Canonical.ReleasedColumn (ReleaseIndex completedMomentum)

set_option autoImplicit false

local instance lineCentreAgesMeasurable : MeasurableSpace completedHilbert.E := borel _
local instance lineCentreAgesBorel : BorelSpace completedHilbert.E := ⟨rfl⟩

variable (c : Constants) (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

/-- The completed source test is equivalent to the spatial momentum cut
on almost every age for any representatives of the spatial sections. -/
theorem completedMomentum_iff_spatialMomentum (j : ℕ)
    (v : Lp completedHilbert.E 2 release) (y : ℝ → Lp completedHilbert.E 2 ν)
    (hy : ∀ᵐ t : ℝ ∂volume, (fun q : Front.Fine × Space3 => v (q.1,t,q.2)) =ᵐ[ν] y t) :
    completedMomentum (x := (elementaryInputs c).witness) μ j v ↔
      ∀ᵐ t : ℝ ∂volume, spatialMomentum μ j (y t) := by
  refine (completedMomentum_iff_literalCentreMomentum (x := (elementaryInputs c).witness) μ j v).trans ?_
  let m : Lp completedHilbert.E 2 release :=
    literalCentreMomentum (x := (elementaryInputs c).witness) μ v
  let E : Set ReleaseIndex := {p | m p ≠ 0 → p.1.1.1 = j ∧ ‖p.2.2‖ ≤ (r j) / 50}
  change (∀ᵐ p ∂release, p ∈ E) ↔ _
  have hE : MeasurableSet E := by
    have hdyad : MeasurableSet {p : ReleaseIndex | p.1.1.1 = j} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hball : MeasurableSet {p : ReleaseIndex | ‖p.2.2‖ ≤ (r j) / 50} :=
      measurableSet_le (continuous_norm.measurable.comp (measurable_snd.comp measurable_snd))
        measurable_const
    convert (measurableSet_eq_fun (Lp.stronglyMeasurable m).measurable measurable_const).union
      (hdyad.inter hball) using 1
    ext p
    simp only [E, mem_ofPred_eq, mem_union, mem_inter_iff]
    tauto
  let hp := lineAgeInsert_preserving μ
  have : SFinite ν := Measure.prod.instSFinite
  have hsections := lineCentreMomentum_sections c μ v y hy
  constructor
  · intro h
    have hAge := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae h)
    filter_upwards [hAge, hsections] with t ht he
    unfold spatialMomentum
    filter_upwards [ht, he] with q hq heq hn
    exact hq (fun hz => hn (heq.symm.trans hz))
  · intro h
    have hprod : ∀ᵐ p : ℝ × Front.Fine × Space3 ∂(volume : Measure ℝ).prod ν,
        lineAgeInsert p ∈ E := by
      apply (Measure.ae_prod_iff_ae_ae (lineAgeInsert.measurable hE)).mpr
      filter_upwards [h, hsections] with t ht he
      unfold spatialMomentum at ht
      filter_upwards [ht, he] with q hq heq hn
      exact hq (fun hz => hn (heq.trans hz))
    filter_upwards [((hp.symm lineAgeInsert).quasiMeasurePreserving.ae hprod)] with p hp'
    rwa [lineAgeInsert.apply_symm_apply] at hp'

end QG.Scalar.Integration.RegisteredClockBlocks
