import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairMass
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialAction

/-! Transfer a spatial action from the age sections to the joint release law. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson
open Canonical.ReleasedColumn (ReleaseIndex)

set_option autoImplicit false

variable (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "spatial" => μ.prod (volume : Measure Space3)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

/-- The spatial action on almost every age section determines the joint action
on strongly measurable release representatives. -/
theorem lineFibre_action (U : Unitary completedHilbert completedHilbert)
    (T : Front.Fine → Front.Fine) (hT : MeasurePreserving T μ μ)
    (B : Space3 ≃ₗᵢ[ℝ] Space3) (Y : Space3)
    {f g : ReleaseIndex → completedHilbert.E} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    {u v : ℝ → Lp completedHilbert.E 2 spatial}
    (hu : ∀ᵐ t : ℝ ∂volume,
      (fun q : Front.Fine × Space3 => f (q.1, t, q.2)) =ᵐ[spatial] ⇑(u t))
    (hv : ∀ᵐ t : ℝ ∂volume,
      (fun q : Front.Fine × Space3 => g (q.1, t, q.2)) =ᵐ[spatial] ⇑(v t))
    (h : ∀ t, v t = lineSpatialAction μ U T hT B Y (u t)) :
    ∀ᵐ p : ReleaseIndex ∂release, g p = U (f (T p.1, p.2.1, B p.2.2 - Y)) := by
  let τ (p : ReleaseIndex) : ReleaseIndex := (T p.1, p.2.1, B p.2.2 - Y)
  have hτ : Measurable τ := (hT.measurable.comp measurable_fst).prodMk
    (measurable_snd.fst.prodMk ((B.continuous.measurable.comp measurable_snd.snd).sub_const Y))
  have hMeas : MeasurableSet {p : ℝ × Front.Fine × Space3 |
      g (lineAgeInsert p) = U (f (τ (lineAgeInsert p)))} :=
    (hg.comp_measurable lineAgeInsert.measurable).measurableSet_eq_fun
      ((unitaryOp U).continuous.comp_stronglyMeasurable
        (hf.comp_measurable (hτ.comp lineAgeInsert.measurable)))
  have he : ∀ᵐ p ∂(volume : Measure ℝ).prod spatial,
      g (lineAgeInsert p) = U (f (τ (lineAgeInsert p))) := by
    let _ : SFinite spatial := Measure.prod.instSFinite
    refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := spatial) hMeas).mpr ?_
    filter_upwards [hu, hv] with t hFun hG
    rw [h t] at hG
    have hPull := (lineSpatialAction_preserving μ T hT B Y).quasiMeasurePreserving.ae_eq_comp hFun
    filter_upwards [hG, lineSpatialAction_ae μ U T hT B Y (u t), hPull] with q hqG hqU hqF
    exact hqG.trans (hqU.trans (congrArg U hqF.symm))
  filter_upwards [((lineAgeInsert_preserving μ).symm lineAgeInsert).quasiMeasurePreserving.ae he]
    with p hp
  simpa only [lineAgeInsert.apply_symm_apply] using hp

end QG.Scalar.Integration.RegisteredClockBlocks
