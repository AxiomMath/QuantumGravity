import QG.Scalar.Integration.Placement.RegisteredClockShell

/-! The slow table supplies both shifts. The full late projection is
read on the inverse placement before selecting the other two factors. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding (radiusCalibration)
open private shell_energy shell_count from QG.Scalar.Integration.Placement.RegisteredClockShell

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ lo hi : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table S n)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- Use the exclusion on this very table at the common opening floor.
The analysis reads the original coefficient space, including unused cells. -/
def RegisteredClockBlocks.marked (Z : RegisteredClockBlocks) (P : FactorMap (elementaryBoundary c))
    (hFixed : ∀ {v : completedHilbert.E}, QG.Scalar.Binding.OccupiedHard.HardFraction X (1/20) v →
      (QG.Scalar.Binding.OccupiedReserve.marked T).fixed.fixed v = 0)
    (G : ∀ a : Cell, Between completedHilbert (QG.Scalar.Binding.OccupiedSynthesis.E c n a))
    (hG : ∀ (j : ℕ) (v : completedHilbert.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then G a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hActions : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := (elementaryInputs c).witness) (n := n)
      G)
    (H : Z.Shell P lo hi) : RegisteredReserveInputs (.marked T) :=
  registeredReserveOfShell (.marked T) (@hFixed) G hG hActions (Z.Q P.map)
    (Z.project P.map) (Z.apart P.map) (fun j => Z.covariance P j (H.actions j))
    (fun j => Z.recoil P j (H.recoil j)) H.positive H.ordered
    (shell_energy Z P H) (shell_count Z P H) (Z.hard P H)

namespace RegisteredReserveInputs

variable {T} (O : RegisteredReserveInputs (.marked T))

/-- The stopped word contains neither the clock rotation nor emission. Use this
prescription to index the two columns, which only inspect the occupied unitary. Its exact
field is identified below for *every* subsequent choice of the two missing maps. -/
def stopped (P : PrincipalFactors c) : Factors (elementaryInputs c).witness where
  particle := P.particle.map
  radial := P.radial.map
  regular := P.regular.map
  placement := P.placement.map
  binding := (QG.Scalar.Binding.PrivateBinding.bind T).map
  clockRotation := LinearIsometryEquiv.refl ℂ _
  occupied := O.occupied.map
  emission := LinearIsometryEquiv.refl ℂ _
  symmetries := by
    have h : (elementaryInputs c).witness.θ.boundary.symmetry.equivariant (LinearIsometryEquiv.refl ℂ _) :=
      ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    let off : FactorMap (elementaryBoundary c) :=
      ⟨LinearIsometryEquiv.refl ℂ _, h, identityControl _, identityControl _⟩
    exact (P.extend (QG.Scalar.Binding.PrivateBinding.bind T) off O.occupied off).symmetries

theorem stopped_field (P : PrincipalFactors c) (clock emission : FactorMap (elementaryBoundary c)) :
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) clock O.occupied emission
    (O.stopped P).finalMap = F.stopped.map ∧ (O.stopped P).stopped = F.stopped.map ∧
      (O.stopped P).particle.symm.trans (O.stopped P).radial = F.spectral.map := by
  refine ⟨?_, rfl, rfl⟩
  ext v
  rfl

end RegisteredReserveInputs
end QG.Scalar.Integration
