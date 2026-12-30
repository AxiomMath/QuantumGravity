import QG.Scalar.Integration.ClockLines.RegisteredLinePositiveRead
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyActions

/-! The actions on the same positive coefficient used by the stopped
release. Translation here is tested before the optical modulation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open private entry_adjoint from QG.Scalar.Integration.Placement.RegisteredBlockHalves
open private pullRelease release_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions
open private pullCentre pullCentre_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift
open private boost_adjoint from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {Z : RegisteredClockBlocks} {j : ℕ} {c : Constants}
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {μ : Measure Front.Fine}
    (A : Z.LineSource P μ j)

local notation "X" => (elementaryInputs c).witness
local notation "putPair" => (fun (u : completedHilbert.E) (a : Z.line.H.E) =>
  Z.put j ((Z.join j).pair u a))
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

def LineSource.PureTranslation : Prop :=
  ∀ Y u, ∃ z, (∀ a, translate X Y (putPair u a) = putPair z a) ∧
    ∀ᵐ p : ReleaseIndex ∂release, A.fibre z p = A.fibre u (p.1,p.2.1,p.2.2 - Y)

variable [IsFiniteMeasure μ]
    (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)
    (V : FactorMap (elementaryBoundary c))

local notation "F" => A.positiveRead g hg b V
local notation "sgn" => (X).θ.boundary.symmetry.sign

private theorem LineSource.positiveRead_motion
    (T G : Op completedHilbert)
    (hV : Function.Commute V.map T)
    (τ : ReleaseIndex → ReleaseIndex) (hτ : MeasurePreserving τ release release)
    (age : ∀ p, (τ p).2.1 = p.2.1)
    (inv : ∀ u a, ∃ z, T.adjoint (putPair u a) = putPair z a)
    (pair : ∀ u, ∃ z, (∀ a, T (putPair u a) = putPair z a) ∧
      ∀ᵐ p : ReleaseIndex ∂release, A.fibre z p = G (A.fibre u (τ p)))
    (v : completedHilbert.E) :
    ∀ᵐ p : ReleaseIndex ∂release, F (T v) p = G (F v (τ p)) := by
  have h := Z.linePair_action (A.data g hg b) A.fibre (A.pair g hg b) T τ
    hτ.quasiMeasurePreserving age (fun _ => 1) (fun _ => G) (fun _ => True) inv (by
      intro u
      obtain ⟨z, hz, h⟩ := pair u
      refine ⟨z, hz, ?_⟩
      filter_upwards [h] with p hp _
      exact hp) (V.map v)
  filter_upwards [A.positiveRead_ae g hg b V (T v),
    hτ.quasiMeasurePreserving.ae (A.positiveRead_ae g hg b V v), h] with p ht hp he
  rw [ht, hp, age]
  erw [entry_adjoint Z V.map j (T v), entry_adjoint Z V.map j v, hV v]
  split
  · exact he trivial
  · exact (map_zero G).symm

/-- All three actions hold on the positive read with one common
placement, on the original measure at each live dyad. -/
theorem LineSource.positiveRead_actions (hrev : MeasurePreserving Front.reverse μ μ)
    (shift : A.PureTranslation) :
    (∀ Y v, ∀ᵐ p : ReleaseIndex ∂release, F (translate X Y v) p = F v (p.1,p.2.1,p.2.2 - Y)) ∧
    (∀ v, ∀ᵐ p : ReleaseIndex ∂release, F (sgn v) p = sgn (F v (Front.reverse p.1,p.2))) ∧
    ∀ (R : Lorentz) (hR : R.L (1,0) = (1,0)) v, ∀ᵐ p : ReleaseIndex ∂release,
      F ((X).F.boost R v) p = (X).F.boost R (F v (p.1,p.2.1,(restLift R hR).momentum.symm p.2.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y
    refine A.positiveRead_motion g hg b V (translate X Y) 1 (V.symmetry.2.2.2.1 (c.length • Y))
      (pullCentre Y) (pullCentre_preserving μ Y) (fun _ => rfl) ?_ (shift Y)
    intro u a
    obtain ⟨z, hz, _⟩ := shift (-Y) u
    exact ⟨z, (DFunLike.congr_fun (lineTranslate_adjoint X Y) _).trans (hz a)⟩
  · refine A.positiveRead_motion g hg b V (unitaryOp sgn) (unitaryOp sgn) V.symmetry.2.1
      _ (release_preserving hrev (LinearIsometryEquiv.refl ℝ Space3)) (fun _ => rfl)
      ?_ A.pairs.scalar
    intro u a
    obtain ⟨z, hz, _⟩ := A.pairs.scalar u
    exact ⟨z, (DFunLike.congr_fun
      (QG.Scalar.Binding.RowSign.sign_selfAdjoint (X).θ.boundary.symmetry).adjoint_eq _).trans (hz a)⟩
  · intro R hR
    let U := unitaryOp ((X).F.boost R)
    refine A.positiveRead_motion g hg b V U U (V.symmetry.2.2.2.2 R hR) _
      (release_preserving (MeasurePreserving.id μ) (restLift R hR).momentum.symm)
      (fun _ => rfl) ?_ (A.pairs.rotation R hR)
    intro u a
    obtain ⟨z, hz, _⟩ := A.pairs.rotation _ (vacancyInverse_rest R hR) u
    exact ⟨z, (DFunLike.congr_fun (boost_adjoint (x := X) R) _).trans (hz a)⟩

end QG.Scalar.Integration.RegisteredClockBlocks
