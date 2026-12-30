import QG.Scalar.Integration.ClockLines.RegisteredLineAbsorb
import QG.Scalar.Integration.ClockLines.RegisteredLineSpectrum
import QG.Scalar.Integration.ClockLines.RegisteredLineFlights

/-! Read both signs of the marked stopped field on the elementary
carrier. The physical guard suffices for both optical actions. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open QG.Scalar.Binding.OccupiedResidualSplit (residual)
open QG.Scalar.Binding.OccupiedEnlargement (travel)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open Canonical.ReleasedColumn (ReleaseIndex travelChart)
open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.OccupiedLineActions (rowGuard pull)
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants}

/-- The remaining optical tests involve only the actual stopped
operator on the travelling leg and labels in the physical guard. -/
structure LineFlights.Optical {x : Realized c} {s : Schedule}
    (P : LineFlights x s) (μ : Measure Front.Fine) (j : ℕ) : Prop where
  measurable : ∀ z, AEStronglyMeasurable (fun p => P.raw j p z) (μ.prod (volume : Measure (ℝ × Space3)))
  modulates : ∀ p, rowGuard s j p →
    (QG.Scalar.Binding.OccupiedEnlargement.travel x j).modulates (P.free j p) (P.before j p) (P.raw j p)
  scalar : ∀ᵐ p : ReleaseIndex ∂(μ.prod (volume : Measure (ℝ × Space3))), rowGuard s j p → ∀ z,
    P.raw j p (x.θ.boundary.symmetry.sign z) =
      x.θ.boundary.symmetry.sign (P.raw j (Front.reverse p.1,p.2) z)
  rotation : ∀ A : Lorentz, ∀ hA : A.L (1,0) = (1,0),
    ∀ᵐ p : ReleaseIndex ∂(μ.prod (volume : Measure (ℝ × Space3))), rowGuard s j p → ∀ z,
      P.raw j p (x.F.boost A z) =
        x.F.boost A (P.raw j (p.1,p.2.1,(restLift A hA).momentum.symm p.2.2) z)

private theorem guarded_action {x : Realized c} {s : Schedule} {μ : Measure Front.Fine}
    (P : LineFlights x s) (j : ℕ) (U : Unitary x.H x.H)
    (T : Front.Fine → Front.Fine) (hT : ∀ q, (T q).1 = q.1) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (h : ∀ᵐ p : ReleaseIndex ∂(μ.prod (volume : Measure (ℝ × Space3))),
      rowGuard s j p → ∀ z, P.raw j p (U z) = U (P.raw j (pull T R p) z)) :
    ∀ᵐ p : ReleaseIndex ∂(μ.prod (volume : Measure (ℝ × Space3))),
      ∀ z, P.raw j p (U z) = U (P.raw j (pull T R p) z) := by
  filter_upwards [h] with p hp z
  by_cases hg : rowGuard s j p
  · exact hp hg z
  · have hq := mt (QG.Scalar.Binding.OccupiedLineActions.rowGuard_pull s j T hT R p).mp hg
    rw [P.zero j _ hg, P.zero j _ hq, zero_apply, zero_apply, map_zero]

set_option quotPrecheck false

variable (Z : RegisteredClockBlocks) {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    {j : ℕ} (D : LineData completedHilbert (Z.H j) μ)
    (P : LineFlights (elementaryInputs c).witness Z.s)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))
local notation "sgn" => (X).θ.boundary.symmetry.sign
local notation "adj" => (Z.put j).toContinuousLinearMap.adjoint

variable (hMate : ∀ u a,
    (elementaryInputs c).witness.θ.boundary.symmetry.mate (Z.put j ((Z.join j).pair u a)) =
      Z.put j ((Z.join j).pair ((elementaryInputs c).witness.θ.boundary.symmetry.mate u)
        (lineReflection Z.line a)))
    (f : completedHilbert.E → ReleaseIndex → completedHilbert.E)
    (hPair : ∀ u a, ∀ᵐ p : ReleaseIndex ∂(μ.prod (volume : Measure (ℝ × Space3))),
      D.coefficient ((Z.join j).pair u a) p = Z.line.Y a (clockSpeed Z.s j * p.2.1) • f u p)

include hPair in
/-- The unplaced coefficient is tested after the true put adjoint.
The joint field, its signed reflection, all momentum cuts and the
trim equalities are conclusions. -/
theorem stoppedActions_of_rows (hrev : MeasurePreserving Front.reverse μ μ)
    (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)
    (hF : D.fourier = signedLineFourier X μ g hg b)
    (hRaw : D.raw = P.raw j) (H : P.Optical μ j)
    (hchart : ∀ k ∈ travelChart c j, outerBand (r j) (frequency c k))
    (hbefore : ∀ Y v, ∀ᵐ p : ReleaseIndex ∂release,
      let q : ReleaseIndex := (p.1,p.2.1,p.2.2 - Y)
      rowGuard Z.s j p → rowGuard Z.s j q →
        (residual X).right.pull (P.before j p) (D.coefficient (adj (translate X Y v)) p) =
          (residual X).right.pull (P.before j q) (D.coefficient (adj v) q))
    (hsign : ∀ v, ∀ᵐ p : ReleaseIndex ∂release,
      D.coefficient (adj (sgn v)) p = sgn (D.coefficient (adj v) (Front.reverse p.1,p.2)))
    (hrot : ∀ A : Lorentz, ∀ hA : A.L (1,0) = (1,0), ∀ v, ∀ᵐ p : ReleaseIndex ∂release,
      D.coefficient (adj ((X).F.boost A v)) p =
        (X).F.boost A (D.coefficient (adj v) (p.1,p.2.1,(restLift A hA).momentum.symm p.2.2))) :
    Z.StoppedActions D (Z.lineReverses c j hMate) := by
  have place := (Z.lineReverses c j hMate).place
  refine ⟨Z.line_trim D hMate f hPair, Z.line_opposite D hMate g hg b hF, ?_, ?_, ?_⟩
  · apply lineMomentum_of_translation X (residual X)
    intro Y v
    exact D.transform_shift X Z.s j (residual X) (Z.put j) place g hg b hF
      (travel X j) (P.free j) (P.before j) hchart (P.physicalFree j)
      (by rw [hRaw]; exact H.modulates) (by rw [hRaw]; exact P.zero j)
      (adj v) (adj (translate X Y v)) Y (hbefore Y v)
  · intro v
    refine D.transform_action X Z.s j (residual X) (travel X j).regroup (Z.put j) place
      g hg b hF sgn Front.reverse hrev (fun _ => rfl) (LinearIsometryEquiv.refl ℝ Space3)
      (QG.Scalar.Binding.OccupiedResidualSplit.sign X) (QG.Scalar.Binding.OccupiedEnlargement.regroup_sign X j)
      ?_ (adj v) (adj (sgn v)) (hsign v)
    rw [hRaw]
    exact guarded_action P j sgn Front.reverse (fun _ => rfl)
      (LinearIsometryEquiv.refl ℝ Space3) H.scalar
  · intro A hA v
    refine D.transform_action X Z.s j (residual X) (travel X j).regroup (Z.put j) place
      g hg b hF ((X).F.boost A) id (MeasurePreserving.id μ) (fun _ => rfl)
      (restLift A hA).momentum.symm (QG.Scalar.Binding.OccupiedResidualSplit.rotate X A hA)
      (QG.Scalar.Binding.OccupiedEnlargement.regroup_rotation X j A hA)
      ?_ (adj v) (adj ((X).F.boost A v)) (hrot A hA v)
    rw [hRaw]
    exact guarded_action P j ((X).F.boost A) id (fun _ => rfl)
      (restLift A hA).momentum.symm (H.rotation A hA)

end QG.Scalar.Integration.RegisteredClockBlocks
