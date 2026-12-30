import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockLiteralMomentum
import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairMass

/-! Centre momentum of the original spatial sections at almost every age. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.Scalar.Microscopic.ClockFibreL2 (hilbertProductFubini hilbertProductFubini_ae)
open QG.Scalar.Microscopic.ReleasedClockResolution
  (CentreL2 centreMomentum literalCentreMomentum literalCentreMomentum_sections
    productCentreMomentum productCentreMomentum_sections)

set_option autoImplicit false

local instance lineCentreSectionsMeasurable : MeasurableSpace completedHilbert.E := borel _
local instance lineCentreSectionsBorel : BorelSpace completedHilbert.E := ⟨rfl⟩

/-- The spatial centre-momentum cut at a fixed dyad and age. -/
def spatialMomentum (μ : Measure Front.Fine) (j : ℕ)
    (g : Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3))) : Prop :=
  ∀ᵐ q ∂μ.prod (volume : Measure Space3),
    productCentreMomentum (H := completedHilbert) g q ≠ 0 →
      q.1.1.1 = j ∧ ‖q.2‖ ≤ (r j) / 50

variable (c : Constants) (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

/-- The literal centre transform on the release measure has the same
spatial section as a centre transform at almost every fixed age. -/
theorem lineCentreMomentum_sections (v : Lp completedHilbert.E 2 release)
    (y : ℝ → Lp completedHilbert.E 2 ν)
    (hy : ∀ᵐ t : ℝ ∂volume, (fun q : Front.Fine × Space3 => v (q.1,t,q.2)) =ᵐ[ν] y t) :
    ∀ᵐ t : ℝ ∂volume, (fun q : Front.Fine × Space3 =>
      literalCentreMomentum (x := (elementaryInputs c).witness) μ v (q.1,t,q.2)) =ᵐ[ν]
        productCentreMomentum (H := completedHilbert) (y t) := by
  let m : Lp completedHilbert.E 2 release :=
    literalCentreMomentum (x := (elementaryInputs c).witness) μ v
  have hSwap : MeasurePreserving Prod.swap ((volume : Measure ℝ).prod μ)
      (μ.prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have hAge : ∀ᵐ t : ℝ ∂volume, ∀ᵐ q ∂μ, ∃ z : CentreL2 completedHilbert,
      z =ᵐ[volume] (fun X => v (q,t,X)) ∧
      centreMomentum z =ᵐ[volume] (fun p => m (q,t,p)) :=
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae
      (literalCentreMomentum_sections (x := (elementaryInputs c).witness) μ v))
  filter_upwards [hAge, hy] with t hage hinput
  have hmeas : Measurable (fun q : Front.Fine × Space3 => m (q.1,t,q.2)) := by
    exact (Lp.stronglyMeasurable m).measurable.comp
      (show Measurable (fun q : Front.Fine × Space3 => (q.1,t,q.2)) by fun_prop)
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmeas
    (Lp.stronglyMeasurable (productCentreMomentum (H := completedHilbert) (y t))).measurable)).mpr ?_
  have hsrc : ∀ᵐ q ∂μ, ∀ᵐ X ∂(volume : Measure Space3), v (q,t,X) = y t (q,X) :=
    Measure.ae_ae_of_ae_prod hinput
  filter_upwards [hage, hsrc, hilbertProductFubini_ae (y t),
    productCentreMomentum_sections (H := completedHilbert) (y t)] with q hq he hyq hmomentum
  obtain ⟨z, hz, hm⟩ := hq
  have hinputEq : (fun X => v (q,t,X)) =ᵐ[(volume : Measure Space3)] fun X => y t (q,X) := he
  have hz' : z = hilbertProductFubini (y t) q :=
    Lp.ext (hz.trans (hinputEq.trans hyq.symm))
  rw [← hz'] at hmomentum
  exact hm.symm.trans hmomentum.symm

end QG.Scalar.Integration.RegisteredClockBlocks
