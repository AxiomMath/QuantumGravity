import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairs
import QG.Scalar.Integration.ClockLines.RegisteredLineExtension

/-! Transfer the three original source tests to the entire adjoint read.
The same transported sources preserve the full cut range. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.OccupiedResidualSplit (residual)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open QG.Scalar.Binding.OccupiedLineActions (rowGuard)
open Canonical.ReleasedColumn (travelChart)
open QG.Scalar.Binding.OccupiedLineActions (pull)
open private release_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions
open private pullCentre pullCentre_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift
open private boost_adjoint from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {Z : RegisteredClockBlocks} {c : Constants} {j : ℕ} {μ : Measure Front.Fine}
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {f : completedHilbert.E → ReleaseIndex → completedHilbert.E}
    (L : Z.LinePairs j μ P f) (D : LineData completedHilbert (Z.H j) μ)
    (hPair : ∀ u a, ∀ᵐ p : ReleaseIndex ∂(μ.prod (volume : Measure (ℝ × Space3))),
      D.coefficient ((Z.join j).pair u a) p = Z.line.Y a (clockSpeed Z.s j * p.2.1) • f u p)

set_option quotPrecheck false

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))
local notation "adj" => (Z.put j).toContinuousLinearMap.adjoint
local notation "sgn" => (X).θ.boundary.symmetry.sign

include L hPair

private theorem LinePairs.before (Y : Space3) (v : completedHilbert.E) :
    ∀ᵐ p : ReleaseIndex ∂release,
      let q : ReleaseIndex := (p.1,p.2.1,p.2.2 - Y)
      rowGuard Z.s j p → rowGuard Z.s j q →
        (residual X).right.pull (P.before j p) (D.coefficient (adj (translate X Y v)) p) =
          (residual X).right.pull (P.before j q) (D.coefficient (adj v) q) := by
  let A (p : ReleaseIndex) := (residual X).right.pull (P.before j p)
  have h := Z.linePair_action D f hPair (translate X Y) (pullCentre Y)
    (pullCentre_preserving μ Y).quasiMeasurePreserving (fun _ => rfl)
    A (A ∘ pullCentre Y) (rowGuard Z.s j) (by
      intro u a
      obtain ⟨z, hz, _⟩ := L.shift (-Y) u
      exact ⟨z, (DFunLike.congr_fun (lineTranslate_adjoint X Y) _).trans (hz a)⟩) (L.shift Y) v
  filter_upwards [h] with p hp q h₁ _
  exact hp h₁

omit L in
private theorem pair_action
    (U : Unitary completedHilbert completedHilbert) (T : Front.Fine → Front.Fine)
    (hT : MeasurePreserving T μ μ) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (inv : ∀ u a, ∃ z,
      (unitaryOp U).adjoint (Z.put j ((Z.join j).pair u a)) = Z.put j ((Z.join j).pair z a))
    (move : ∀ u, ∃ z, (∀ a, U (Z.put j ((Z.join j).pair u a)) = Z.put j ((Z.join j).pair z a)) ∧
      ∀ᵐ p : ReleaseIndex ∂release, f z p = U (f u (pull T R p)))
    (v : completedHilbert.E) :
    ∀ᵐ p : ReleaseIndex ∂release,
      D.coefficient (adj (U v)) p = U (D.coefficient (adj v) (pull T R p)) := by
  have h := Z.linePair_action D f hPair (unitaryOp U) (pull T R)
    (release_preserving hT R).quasiMeasurePreserving (fun _ => rfl)
    (fun _ => 1) (fun _ => unitaryOp U) (fun _ => True) inv (by
      intro u
      obtain ⟨z, hz, h⟩ := move u
      refine ⟨z, hz, ?_⟩
      filter_upwards [h] with p hp _
      exact hp) v
  filter_upwards [h] with p hp
  exact hp trivial

/-- All signed joint tests come from the original pair read, the
optical tests on the actual guard and the common Fourier seed. -/
theorem LinePairs.stoppedActions [IsFiniteMeasure μ] (hrev : MeasurePreserving Front.reverse μ μ)
    (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)
    (hF : D.fourier = signedLineFourier X μ g hg b)
    (hRaw : D.raw = P.raw j) (H : P.Optical μ j)
    (hchart : ∀ k ∈ travelChart c j, outerBand (r j) (frequency c k)) :
    Z.StoppedActions D (Z.lineReverses c j L.reversal) := by
  refine Z.stoppedActions_of_rows D P L.reversal f hPair hrev g hg b hF hRaw H hchart
    (L.before D hPair) ?_ ?_
  · refine pair_action D hPair sgn Front.reverse hrev (LinearIsometryEquiv.refl ℝ Space3) ?_ L.scalar
    intro u a
    obtain ⟨z, hz, _⟩ := L.scalar u
    exact ⟨z, (DFunLike.congr_fun (QG.Scalar.Binding.RowSign.sign_selfAdjoint (X).θ.boundary.symmetry).adjoint_eq _).trans (hz a)⟩
  · intro A hA
    refine pair_action D hPair ((X).F.boost A) id (MeasurePreserving.id μ)
      (restLift A hA).momentum.symm ?_ (L.rotation A hA)
    intro u a
    obtain ⟨z, hz, _⟩ := L.rotation _ (vacancyInverse_rest A hA) u
    exact ⟨z, (DFunLike.congr_fun (boost_adjoint (x := X) A) _).trans (hz a)⟩

end QG.Scalar.Integration.RegisteredClockBlocks
