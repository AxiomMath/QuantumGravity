import QG.Scalar.Fields.Newton.Cubic.NewtonAffineRadial
import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily
import QG.Scalar.Dynamics.Einstein.Opening.ShrinkingCompact

/-! Graph and radial comparison tests for the actual shrinking launch. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson Fields Recognition QG.Approximation
open QG.Geometry (freeEnergy)
open QG.Scalar.Geometry (energyData_zero xNorm_zero)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o

/-- The launch has a first physical energy graph and is close to the radial
entry, whose pulsed first spatial graph is centred at the launch momentum. -/
theorem opening_launch_tests (orders : QG.Scalar.Integration.RegisteredCutOrders X₀)
    (hLow : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    {pack : Packets X₀} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data pack collision (D.factors F p o))
    {n : ℕ} (z : Fin n → Label) (L b : ℕ → ℝ) (u : ℕ → Label)
    (hL : Tendsto L atTop atTop) (_hp : ∀ k, 0 < L k) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k ∧ smallData D.s (b k • u k)) :
    let a (k : ℕ) := b k • u k
    let r (k : ℕ) := newtonParticleEntry (D.factors F p o) (lateShear c) completedSectors
      whiteBasis (L k) (a k) completedSectors.vac
    let v (k : ℕ) := launch W (a k) (L k)
    ∀ᶠ k in atTop, (X₀).D.energy.graphBound 1 (v k) ((L k)^(1+1/8 : ℝ)) ∧
      ‖(X₀).energyMap (v k) - (D.factors F p o).radial (r k)‖ ≤ (L k)⁻¹ ∧
      ∃ q, Graph ((X₀).F.charge.mult fun p => (‖p.2 - L k • momentum3 (a k)‖ : ℂ))
        (R.pulse.apply (r k)) q ∧ ‖q‖ ≤ (L k)^(1/16 : ℝ) := by
  intro a r v
  let K := insert (0 : Label) (range a)
  have ha (k : ℕ) : a k ∈ K := mem_insert_of_mem _ (mem_range_self k)
  have hK : IsCompact K := opening_shrinking_compact z b u hb fun k => ⟨(hu k).1, (hu k).2.1⟩
  have hSpan : K ⊆ Submodule.span ℝ (range z) := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hu k).1
  have hSize : ∀ x ∈ K, xNorm 6 (energyData c x) ≤ D.δ := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
    · rw [energyData_zero, xNorm_zero]
      exact D.entranceSize.1.le
    · exact (D.entrance _ (hu k).2.2.2).2.1
  have hGood := opening_goodFamily E z K hK hSpan D.entranceSize hSize
  have hθ : (X₀).θ.boundary = (lateShear c).boundary completedSectors whiteBasis := rfl
  have hF : (X₀).F = completedSectors.fock c.hbar := rfl
  have hAssign : Assigned X₀ (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have hGraph := newtonOpening_compact_powerGraph hAssign orders W (lateShear c)
    completedSectors whiteBasis hθ K hK 1 (1/8) (by norm_num)
  have hPlace := newton_unplaced_launch hAssign W E (lateShear c) completedSectors whiteBasis
    hθ (D.centres F p o le_rfl) hLow K hK hGood 1
  have hSpatial := newton_launch_spatial R (lateShear c) completedSectors whiteBasis hF K hK
  filter_upwards [hL.eventually hGraph, hL.eventually hPlace, hL.eventually hSpatial]
    with k hkGraph hkPlace hkSpatial
  refine ⟨?_, ?_, hkSpatial (a k) (ha k)⟩
  · simpa only [Nat.cast_one] using hkGraph (a k) (ha k)
  · have hMap :
        (X₀).energyMap (newtonUnplaced (D.factors F p o) (lateShear c)
          completedSectors whiteBasis (L k) (a k) completedSectors.vac) =
          (D.factors F p o).radial (r k) := by
      change (X₀).energyMap ((D.factors F p o).particle (r k)) = _
      rw [hAssign.1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← hMap, ← map_sub, (X₀).energyMap.norm_map]
    have hComparison := hkPlace (a k) (ha k)
    rw [pow_one] at hComparison
    exact hComparison

end QG.Scalar.Dynamics.Einstein
