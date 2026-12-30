import QG.Scalar.Integration.Placement.RegisteredPlacedHeads
import QG.Scalar.Integration.Placement.RegisteredLatePowers
import QG.Scalar.Integration.Emission.RegisteredReceiptInverse

/-! Pass the single reverse loss to the actual physical energy at both
cuts. The spectral particle cancels before the placed entrance test.
The order-two instance is the caught receipt with moment 20/3. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredOpeningColumns

open ScalarModel
open ScalarModel.BH Witness Boson QG.Approximation QG.Spectral
open QG.Scalar.Binding.PhysicalBindingFactor (bind)
open QG.Scalar.Binding.MovingShiftGraph (HeadBand)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads
  factorUnitary completion)
open RegisteredHead (OnStrips head_fixed)
open private physicalInverseOrder powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders
open private receipt_of_orders from QG.Scalar.Integration.Emission.RegisteredReceiptInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem cancel_principal {c : Constants} (G : FactorFamily (elementaryBoundary c))
    (W : Unitary (elementaryBoundary c).H (elementaryBoundary c).H) {p q : ℝ}
    (hr : PowerOrderOn (elementaryBoundary c).boundary.fock.energy G.radial.map.symm univ p p)
    (hz : PowerOrderOn (elementaryBoundary c).boundary.fock.energy G.regular.map.symm univ p p)
    (ht : PowerOrderOn (elementaryBoundary c).boundary.fock.energy
      (W.trans G.placement.map).symm univ p q) :
    PowerOrderOn (elementaryBoundary c).boundary.fock.energy
      ((principalInverse G).trans W.symm) univ p q := by
  have he : (principalInverse G).trans W.symm =
      (G.radial.map.symm.trans G.regular.map.symm).trans (W.trans G.placement.map).symm := by
    apply LinearIsometryEquiv.ext
    intro v
    change W.symm (principalInverse G v) =
      W.symm (G.placement.map.symm (G.regular.map.symm (G.radial.map.symm v)))
    rw [principalInverse_apply]
  rw [he]
  exact powerOrder_trans (powerOrder_trans hr hz) ht

variable {c : Constants} {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "F" => L.family H P
local notation "V" => P.placement.map

variable {axes : WeightedAxes} {m k : ℕ → ℕ}
    (f : CutPlan (L.family H P).finalLaws axes m) (s : CutPlan (L.family H P).stopLaws axes k)
    (o z : OperatingData completedHilbert)
    (strips : OnStrips (elementaryInputs c).witness n P.placement.map)
    (band : HeadBand (elementaryInputs c).witness (fun j v => P.placement.map (O.Q j v)) r)
    (radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (elementaryInputs c).witness (true, j) 0).reads v →
      P.placement.map v = v)
    (hg : CompletionGrowth (elementaryBoundary c).boundary.fock.energy (completion L.bank))

local notation "Xf" => finalCut F f o
local notation "Xs" => stoppedCut F s z

include strips band radial hg

theorem sharpInverse {q : ℝ} (hq : 0 ≤ q)
    (hr : PowerOrderOn E P.radial.map.symm univ (lateInverseOrder q) (lateInverseOrder q))
    (hz : PowerOrderOn E P.regular.map.symm univ (lateInverseOrder q) (lateInverseOrder q))
    (hv : PowerOrderOn E (V).symm univ (lateInverseOrder q) q) :
    (∃ M ≥ (0 : ℝ), ∀ u w, Graph ((Xf).D.energy.power (lateInverseOrder q)) u w →
      (E).graphBound q ((Xf).J.symm u) (M * ‖w‖)) ∧
    (∃ M ≥ (0 : ℝ), ∀ u w, Graph ((Xs).D.energy.power (lateInverseOrder q)) u w →
      (E).graphBound q ((Xs).J.symm u) (M * ‖w‖)) := by
  obtain ⟨hf, hs⟩ := L.placed_inverse H P hq hv strips band radial hg
  constructor
  · apply physicalInverseOrder (MapLaws.energyTransport (F).maps)
    exact cancel_principal (F) (finalLateMap F) hr hz hf
  · apply physicalInverseOrder (MapLaws.energyTransport (F).stopMaps)
    exact cancel_principal (F) (stoppedLateMap F) hr hz hs

theorem sharpReceipts (g : RegisteredLateGrowth F)
    (hr : ∀ p, 0 ≤ p → PowerOrderOn E P.radial.map univ p p ∧ PowerOrderOn E P.radial.map.symm univ p p)
    (hz : ∀ p, 0 ≤ p → PowerOrderOn E P.regular.map univ p p ∧ PowerOrderOn E P.regular.map.symm univ p p)
    (hv : ∀ p, 0 ≤ p → PowerOrderOn E V univ p p ∧ PowerOrderOn E (V).symm univ (lateInverseOrder p) p) :
    ReceiptInverse Xf ∧ ReceiptInverse Xs := by
  have hi (q : ℝ) (hq : 0 ≤ q) :=
    L.sharpInverse H P f s o z strips band radial hg hq
      (hr _ (by unfold lateInverseOrder; positivity)).2
      (hz _ (by unfold lateInverseOrder; positivity)).2 (hv _ hq).2
  have h₁ := hi 1 zero_le_one
  have h₂ := hi 2 (by norm_num)
  have hp : (0:ℝ) ≤ 2 := by norm_num
  have h₃ := g.forward f s o z hp (hr _ hp).1 (hz _ hp).1 (hv _ hp).1
  exact ⟨receipt_of_orders Xf h₁.1 h₂.1 h₃.1, receipt_of_orders Xs h₁.2 h₂.2 h₃.2⟩

end QG.Scalar.Integration.RegisteredOpeningColumns
