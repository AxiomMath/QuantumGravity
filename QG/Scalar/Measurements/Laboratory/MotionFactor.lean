import QG.Scalar.Measurements.Laboratory.MotionCells
import QG.Scalar.Measurements.Laboratory.MotionGuards
import QG.Scalar.Measurements.Laboratory.MotionSquare
import QG.Scalar.Measurements.Laboratory.SelectedPrices
import QG.Scalar.Measurements.Laboratory.PrincipalSources
import QG.Scalar.Integration.Splitting.RegisteredSplittingFactor

/-! The extra summand of the physical placement. Pick the ordinary
calendar, finite-fibre projections, upper cells and the exchange after
the two earlier maps, before the opening or either registered cut. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Scalar.Integration Witness
open Canonical.RadialDelay (UpperMesh)
open Scattering.RadialRegistration (base)
open private control from QG.Scalar.Integration.Splitting.RegisteredSplittingFactor

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace ElementaryPlan

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
    {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)

/-- Both energy directions have order one. -/
def factor : FactorMap (elementaryBoundary c) where
  map := Y.motion G
  symmetry := Y.motion_symmetry G
  forward := control fun p hp => ((Y.motion_swap G).powers p hp).1
  backward := control fun p hp => ((Y.motion_swap G).powers p hp).2

/-- For the earlier placement it suffices to check the generator tests
of the original guard. This applies before the laboratory is added. -/
theorem old_fixes {s : Schedule} {J : ℝ} (A : Guard.Cut (base c) s J)
    (R : Op completedHilbert) (hR : IsSelfAdjoint R)
    (S : Set completedHilbert.E) {V : Unitary completedHilbert completedHilbert}
    (rest : ∀ v, A.Pg v = 0 → R v = 0 → V v = v)
    (span : ∀ v, R v ∈ closure (Submodule.span ℂ S : Set completedHilbert.E))
    (separate : ∀ u ∈ S, OutsideLabels (base c) u) :
    ∀ j v, V (Y.cut j v) = Y.cut j v := by
  intro j v
  by_cases hj : Y.start ≤ j
  · exact principal_fixes_projection A R hR S rest span separate (Y.ready j hj).1.1 (Y.tests hj).1 v
  · rw [show Y.cut j = 0 from dite_eq_right hj, zero_apply, map_zero]

/-- At every prescribed Newton reserve the plan can start high enough
for the entire displacement to vanish on that reserve. -/
theorem exists_on_mesh (c : Constants) (P Q : ℕ → JointPrice) (M : UpperMesh)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ (Y : ElementaryPlan c P Q) (G : ∀ j, Y.start ≤ j → Bins M j),
      ∀ v, SquareCap (base c) R v → (Y.factor G).map v = v := by
  obtain ⟨N, hN⟩ := (eventually_motion_square c M R hR).exists
  let Y := (onMesh c P Q M).postpone N
  let G := fun (j : ℕ) (hj : Y.start ≤ j) => bins c P Q M j ((le_max_left _ _).trans hj)
  exact ⟨Y,G,hN Y (le_max_right _ _) G⟩

end ElementaryPlan

/-- Choose the joint prices, the stage diagonal and the physical
laboratory extension of the placement simultaneously. -/
theorem selected_plan {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V₀ : FactorMap (elementaryBoundary c))
    (hQ : JointOrders (completedSectors.fock c.hbar) Q.map)
    (hV₀ : JointOrders (completedSectors.fock c.hbar) V₀.map)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ (P T : ℕ → JointPrice) (Y : ElementaryPlan c P T) (G : ∀ j, Y.start ≤ j → Bins S.mesh j),
      Prepriced c V₀.map ((Z.regular Q).map.trans (RadialRegistration.factor S.core b).map) P T ∧
      ∀ v, SquareCap (base c) R v → (Y.factor G).map v = v := by
  obtain ⟨P,T,h⟩ := selected_prices S b Z Q V₀ hQ hV₀
  obtain ⟨Y,G,hG⟩ := ElementaryPlan.exists_on_mesh c P T S.mesh R hR
  exact ⟨P,T,Y,G,h,hG⟩

end QG.Scalar.Measurements.Laboratory
