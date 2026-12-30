import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRecoilCoarea
import QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead

/-! Graph measure and almost-everywhere transport for the physical moving read. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.ReserveFibre
open scoped ENNReal

namespace QG.Scalar.Binding.HardFibreProduct

variable {c : Constants} {n : ℕ} [NeZero n] (H : HardFibreDensity.Patch c n)

private abbrev Base := ℝ × Space3
abbrev OrderedOccupation (n : ℕ) := Occupation × Coefficient (n := n)

def orderedMeasure (n : ℕ) : Measure (OrderedOccupation n) :=
  occupationMeasure.prod ((volume : Measure (Shell (n+1))).prod occupationMeasure)

def fibreMeasure (z : Base) : Measure (OrderedOccupation n) :=
  occupationMeasure.prod (H.hardMeasure.recoiling z.1 z.2)

private theorem lintegral_fibreMeasure_measurable
    {F : Base × OrderedOccupation n → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z => ∫⁻ e, F (z,e) ∂fibreMeasure H z) := by
  have hm : Measurable (fun z : Base × Occupation =>
      ∫⁻ v, F (z.1,z.2,v) ∂H.hardMeasure.recoiling z.1.1 z.1.2) :=
    measurable_recoil_lintegral H measurable_fst
      (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hE (z : Base) :
      (∫⁻ e, F (z,e) ∂fibreMeasure H z) =
        ∫⁻ t, ∫⁻ v, F (z,t,v) ∂H.hardMeasure.recoiling z.1 z.2 ∂occupationMeasure := by
    have ht : Measurable (fun e : OrderedOccupation n => F (z,e)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod _ ht.aemeasurable
  rw [funext hE]
  exact hm.lintegral_prod_right'

private def fibreGraphKernel (z : Base) : Measure (Base × OrderedOccupation n) :=
  Measure.map (fun e => (z,e)) (fibreMeasure H z)

private theorem measurable_fibreGraphKernel : Measurable (fibreGraphKernel H) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let F : Base × OrderedOccupation n → ℝ≥0∞ := A.indicator fun _ => 1
  have hF : Measurable F := measurable_const.indicator hA
  have hE (z : Base) : fibreGraphKernel H z A = ∫⁻ e, F (z,e) ∂fibreMeasure H z := by
    rw [fibreGraphKernel, ← lintegral_indicator_one hA]
    change (∫⁻ e, F e ∂Measure.map (fun e => (z,e)) (fibreMeasure H z)) = _
    exact lintegral_map hF (measurable_const.prodMk measurable_id)
  rw [funext hE]
  exact lintegral_fibreMeasure_measurable H hF

/-- Joint measure on the independent hard total and the ordered occupations. -/
def fieldMeasure : Measure (Base × OrderedOccupation n) :=
  (volume : Measure Base).bind (fibreGraphKernel H)

theorem fieldMeasure_lintegral {F : Base × OrderedOccupation n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂fieldMeasure H) = ∫⁻ z : Base, ∫⁻ e, F (z,e) ∂fibreMeasure H z := by
  rw [fieldMeasure, Measure.lintegral_bind (measurable_fibreGraphKernel H).aemeasurable hF.aemeasurable]
  exact lintegral_congr fun z => lintegral_map hF (measurable_const.prodMk measurable_id)

def physicalGraph (c : Constants) (e : OrderedOccupation n) : Base × OrderedOccupation n :=
  (centreTotals c e.2,e)

omit [NeZero n] in
theorem physicalGraph_measurable : Measurable (physicalGraph (n := n) c) :=
  ((centreTotals_measurable (c := c) (n := n)).comp measurable_snd).prodMk measurable_id

/-- Substituting the physical hard energy and total centre momentum into
a joint section pushes the ordered Lebesgue-counting law to the exact
field measure. This also transports arbitrary almost-everywhere reads. -/
theorem physicalGraph_measurePreserving :
    MeasurePreserving (physicalGraph (n := n) c) (orderedMeasure n) (fieldMeasure H) := by
  refine ⟨physicalGraph_measurable, ?_⟩
  apply Measure.ext
  intro A hA
  let F : Base × OrderedOccupation n → ℝ≥0∞ := A.indicator fun _ => 1
  have hF : Measurable F := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  change (∫⁻ e, F e ∂Measure.map (physicalGraph c) (orderedMeasure n)) =
    ∫⁻ e, F e ∂fieldMeasure H
  rw [lintegral_map hF physicalGraph_measurable, fieldMeasure_lintegral H hF]
  exact travelling_recoil_lintegral H hF

end QG.Scalar.Binding.HardFibreProduct
