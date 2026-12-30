import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreAges
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreSpace
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

/-! The age representation of the actual completed source. The
coefficient keeps its full fine label and spatial measure. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex completedMomentum)
open Records.RotorFubini (productFubini ae_productFubini_coe)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

private theorem ageSpatial_countable :
    MeasurableSpace.CountablyGenerated (Front.Fine × Space3) := by
  let _ : MeasurableSpace.CountablyGenerated (ℕ → ℂ) := inferInstance
  let _ : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
    MeasurableSpace.instCountablyGeneratedProd
  let _ : MeasurableSpace.CountablyGenerated Front.Fine :=
    MeasurableSpace.instCountablyGeneratedProd
  exact MeasurableSpace.instCountablyGeneratedProd

attribute [local instance] ageSpatial_countable

variable (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))
local notation "E" => Lp completedHilbert.E 2 ν

/-- Read the same coefficient by Lebesgue age first. -/
def lineAgeView : Lp completedHilbert.E 2 release →ₗᵢ[ℂ] Lp E 2 (volume : Measure ℝ) :=
  (productFubini (V := completedHilbert.E) (volume : Measure ℝ) ν).toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ (lineAgeInsert_preserving μ))

theorem lineAgeView_ae (v : Lp completedHilbert.E 2 release) :
    ∀ᵐ t : ℝ ∂volume, (fun q : Front.Fine × Space3 => v (q.1,t,q.2)) =ᵐ[ν] lineAgeView μ v t := by
  let w := Lp.compMeasurePreserving _ (lineAgeInsert_preserving μ) v
  have h := Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving v (lineAgeInsert_preserving μ))
  filter_upwards [h, ae_productFubini_coe w] with t ht hw
  exact (hw.trans ht).symm

theorem lineAgeView_momentum (c : Constants) (j : ℕ) (v : Lp completedHilbert.E 2 release) :
    completedMomentum (x := (elementaryInputs c).witness) μ j v ↔
      ∀ᵐ t : ℝ ∂volume, lineAgeView μ v t ∈ spatialSpace μ j := by
  simp only [mem_spatialSpace, completedMomentum_iff_spatialMomentum c μ j v (lineAgeView μ v)
    (lineAgeView_ae μ v)]

/-- Taking the age representation commutes with the scaled clock
read on each joined pair. -/
theorem lineAgeView_pair (Z : RegisteredClockBlocks) (j : ℕ)
    (v : Lp completedHilbert.E 2 release) (a : Z.line.H.E)
    (f : ReleaseIndex → completedHilbert.E) (y : ℝ → E)
    (hv : ∀ᵐ p : ReleaseIndex ∂release, v p = Z.line.Y a (clockSpeed Z.s j * p.2.1) • f p)
    (hy : ∀ᵐ t : ℝ ∂volume, (fun p : Front.Fine × Space3 => f (p.1,t,p.2)) =ᵐ[ν] y t) :
    ∀ᵐ t : ℝ ∂volume, lineAgeView μ v t = Z.line.Y a (clockSpeed Z.s j * t) • y t := by
  have h := Measure.ae_ae_of_ae_prod ((lineAgeInsert_preserving μ).quasiMeasurePreserving.ae hv)
  filter_upwards [lineAgeView_ae μ v, h, hy] with t he ht ht'
  apply Lp.ext
  filter_upwards [he, ht, ht', Lp.coeFn_smul (Z.line.Y a (clockSpeed Z.s j * t)) (y t)]
    with p hp h₁ h₂ h₃
  change v (p.1,t,p.2) = Z.line.Y a (clockSpeed Z.s j * t) • f (p.1,t,p.2) at h₁
  exact hp.symm.trans (h₁.trans ((congrArg (fun u => Z.line.Y a (clockSpeed Z.s j * t) • u)
    h₂).trans h₃.symm))

end QG.Scalar.Integration.RegisteredClockBlocks
