import QG.Scalar.Integration.ClockLines.RegisteredLineGram
import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairGram
import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairRead
import QG.Scalar.Integration.ClockLines.RegisteredLineStore

/-! Construct the coefficient, complementary store and both Fourier
maps on one original clock block. The optical suppliers and the
source read precede the choice of binding and placement. -/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex travelChart)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The physical data tested on individual ages and unplaced sources. -/
structure LineSource (Z : RegisteredClockBlocks) {c : Constants}
    (P : LineFlights (elementaryInputs c).witness Z.s) (μ : Measure Front.Fine) (j : ℕ) where
  negative : Op completedHilbert
  fibre : completedHilbert.E → ReleaseIndex → completedHilbert.E
  gram : Z.LineGram j μ negative fibre
  pairs : Z.LinePairs j μ P fibre
  optics : P.Optical μ j

namespace LineSource

variable {Z : RegisteredClockBlocks} {c : Constants} {μ : Measure Front.Fine} {j : ℕ}
    {P : LineFlights (elementaryInputs c).witness Z.s} (A : Z.LineSource P μ j)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

include A in
theorem reverse : Z.Reverses c j := Z.lineReverses c j A.pairs.reversal

variable [IsFiniteMeasure μ] (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)

private theorem exists_data :
    ∃ D : LineData completedHilbert (Z.H j) μ,
      D.raw = P.raw j ∧ D.fourier = signedLineFourier X μ g hg b ∧
      (∀ u a, ∀ᵐ p : ReleaseIndex ∂release,
        D.coefficient ((Z.join j).pair u a) p = Z.line.Y a (clockSpeed Z.s j * p.2.1) • A.fibre u p) ∧
      Function.Surjective D.store ∧
        ∀ v, ‖D.store v‖ = ‖(Z.join j).left.pull A.negative v‖ := by
  obtain ⟨K, store, onto, norm, pair⟩ := Z.exists_line_store j A.negative A.gram.negative
  have hGram (u : completedHilbert.E) (a : Z.line.H.E) (v : completedHilbert.E) (d : Z.line.H.E) :
      ⟪A.gram.read u a, A.gram.read v d⟫_ℂ +
        ⟪store ((Z.join j).pair u a), store ((Z.join j).pair v d)⟫_ℂ =
        ⟪(Z.join j).pair u a, (Z.join j).pair v d⟫_ℂ := by
    rw [pair, A.gram.inner, (Z.join j).inner, sub_mul, sub_add_cancel]
  obtain ⟨coeff, hc, hs⟩ := Z.linePair_extension j store A.gram.read hGram
  refine ⟨⟨coeff, K, store, hs, P.raw j, P.contract j, A.optics.measurable,
    signedLineFourier X μ g hg b⟩, rfl, rfl, ?_, onto, norm⟩
  intro u a
  change ∀ᵐ p : ReleaseIndex ∂release, coeff ((Z.join j).pair u a) p = _
  rw [hc]
  exact A.gram.read_ae u a

/-- The same release window and shear serve both signs. -/
def data : LineData completedHilbert (Z.H j) μ :=
  (A.exists_data g hg b).choose

theorem raw : (A.data g hg b).raw = P.raw j := (A.exists_data g hg b).choose_spec.1

theorem fourier : (A.data g hg b).fourier = signedLineFourier X μ g hg b :=
  (A.exists_data g hg b).choose_spec.2.1

theorem pair (u : completedHilbert.E) (a : Z.line.H.E) :
    ∀ᵐ p : ReleaseIndex ∂release, (A.data g hg b).coefficient ((Z.join j).pair u a) p =
      Z.line.Y a (clockSpeed Z.s j * p.2.1) • A.fibre u p :=
  (A.exists_data g hg b).choose_spec.2.2.1 u a

theorem unused :
    Function.Surjective (A.data g hg b).store ∧
      ∀ v, ‖(A.data g hg b).store v‖ = ‖(Z.join j).left.pull A.negative v‖ :=
  (A.exists_data g hg b).choose_spec.2.2.2

theorem stopped (hrev : MeasurePreserving Front.reverse μ μ)
    (hchart : ∀ k ∈ travelChart c j, outerBand (r j) (frequency c k)) :
    Z.StoppedActions (A.data g hg b) A.reverse :=
  A.pairs.stoppedActions (A.data g hg b) (A.pair g hg b) hrev g hg b
    (A.fourier g hg b) (A.raw g hg b) A.optics hchart

end LineSource

end QG.Scalar.Integration.RegisteredClockBlocks
