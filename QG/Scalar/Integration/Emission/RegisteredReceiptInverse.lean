import QG.Scalar.Integration.Placement.RegisteredLatePowers
import QG.Scalar.Integration.Emission.RegisteredReceiptLocalGraph

/-! Endpoint prices for the caught columns at either registration.
The common exponent 20/3 is needed only on the attained field law.
The return of the dated precursor is supplied by the forward map. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.Null Witness Boson QG.Approximation QG.Recognition QG.Spectral
open QG.Scalar.Binding.ReceiptPrecursorChargeRate (occupationCoordinates)
open QG.Scalar.Binding.ReceiptLocalBranchGraph (caught_field_power_iff_moment dated_first_graph_of_reached_return)
open private lp_norm_bound from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate
open private graphBound_lower from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants}

/-- All equipment, marks and incident vectors share the same two
ordinary prices. The caught input carries its actual joint graph. -/
def ReceiptInverse (x : Realized c) : Prop :=
  ∃ M ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {barrier : Barrier} {span : Body.Span barrier}
    {R T a b : ℝ} {L : Body.Catch span R T a b} {H : Harmonics}
    (W : Body.Swap x H L) (v : W.kit.H.E),
    CaughtReceiptFirstTransfer W v M ∧
    ∀ {ρ : State x.H}, VectorInput W.kit.split.left.pull v ρ →
      ∀ {B : ℝ}, 0 ≤ B →
      Integrable (fun e => (1 + e) ^ (20/3 : ℝ)) (stateLaw ρ x.D.energy) →
      (∫ e, (1 + e) ^ (20/3 : ℝ) ∂stateLaw ρ x.D.energy) ≤ B ^ 2 →
      (∃ y : lp (fun _ : Fin L.count → ℕ => x.H.E) 2,
        (∀ i, Graph (x.F.energy.power 2) (x.J.symm (occupationCoordinates W v i)) (y i)) ∧
        ‖y‖ ≤ K * B) ∧
      ∀ (hR : 0 < R), 1 ≤ R → ∀ z, Graph ((QG.Scalar.Binding.ReceiptFreeCharge.ofSwap W).total.power 2) v z →
        ∃ w, Graph (QG.Scalar.Binding.ReceiptFreeCharge.ofSwap W).total.operator
          (W.kit.split.left.pull (unitaryOp (datedReceiptPrecursor x H hR)) v) w

private theorem receipt_of_orders (x : Realized c)
    (h₁ : ∃ M ≥ (0 : ℝ), ∀ v w, Graph (x.D.energy.power (lateInverseOrder 1)) v w →
      x.F.energy.graphBound 1 (x.J.symm v) (M * ‖w‖))
    (h₂ : ∃ K ≥ (0 : ℝ), ∀ v w, Graph (x.D.energy.power (lateInverseOrder 2)) v w →
      x.F.energy.graphBound 2 (x.J.symm v) (K * ‖w‖))
    (h₃ : ∃ N ≥ (0 : ℝ), ∀ v w, Graph (x.F.energy.power 2) v w →
      x.D.energy.graphBound 2 (x.J v) (N * ‖w‖)) : ReceiptInverse x := by
  obtain ⟨M, hM, hm⟩ := h₁
  obtain ⟨K, hK, hk⟩ := h₂
  obtain ⟨N, hN, hn⟩ := h₃
  refine ⟨M, hM, K, hK, ?_⟩
  intro barrier span R T a b L H W v
  refine ⟨fun i w => hm (occupationCoordinates W v i) w, ?_⟩
  intro ρ hρ B hB hi hb
  have hp : 2 * lateInverseOrder 2 = (20/3 : ℝ) := by norm_num [lateInverseOrder]
  obtain ⟨y, hy, hyb⟩ := (caught_field_power_iff_moment W (lateInverseOrder 2) hρ hB).mpr
    (by rw [hp]; exact ⟨hi, hb⟩)
  choose z hz hzb using fun i => hk _ (y i) (hy i)
  let Z : lp (fun _ : Fin L.count → ℕ => x.H.E) 2 :=
    ⟨z, ((lp.memℓp y).norm.const_smul K).mono hzb⟩
  refine ⟨⟨Z, hz, (lp_norm_bound hK hzb).trans (mul_le_mul_of_nonneg_left hyb hK)⟩, ?_⟩
  intro hR hLarge u hu
  refine dated_first_graph_of_reached_return W hR hLarge hu Z hz hN ?_
  intro i w hw
  exact graphBound_lower x.D.positive (by norm_num : (1:ℝ) ≤ 2) (hn _ w hw)

namespace RegisteredLateGrowth

variable {P : WeightedAxes} {m k : ℕ → ℕ} {F : FactorFamily (elementaryBoundary c)}
    (g : RegisteredLateGrowth F)
    (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o s : OperatingData completedHilbert)

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "q₂" => lateInverseOrder 2

include g in
theorem receipts
    (radial : PowerOrderOn E F.radial.map univ 2 2 ∧ PowerOrderOn E F.radial.map.symm univ q₂ q₂)
    (regular : PowerOrderOn E F.regular.map univ 2 2 ∧ PowerOrderOn E F.regular.map.symm univ q₂ q₂)
    (placement : PowerOrderOn E F.placement.map univ 2 2 ∧ PowerOrderOn E F.placement.map.symm univ q₂ q₂) :
    ReceiptInverse (finalCut F p o) ∧ ReceiptInverse (stoppedCut F q s) := by
  have lower {U : Unitary completedHilbert completedHilbert} (h : PowerOrderOn E U univ q₂ q₂) :
      PowerOrderOn E U univ (lateInverseOrder 1) (lateInverseOrder 1) :=
    powerOrderOn_of_higher (elementaryBoundary c).free.positive (by norm_num [lateInverseOrder])
      (by norm_num [lateInverseOrder]) h
  have h₁ := g.inverse p q o s zero_le_one (lower radial.2) (lower regular.2) (lower placement.2)
  have h₂ := g.inverse p q o s (by norm_num : (0:ℝ) ≤ 2) radial.2 regular.2 placement.2
  have h₃ := g.forward p q o s (by norm_num : (0:ℝ) ≤ 2) radial.1 regular.1 placement.1
  exact ⟨receipt_of_orders (finalCut F p o) h₁.1 h₂.1 h₃.1,
    receipt_of_orders (stoppedCut F q s) h₁.2 h₂.2 h₃.2⟩

end RegisteredLateGrowth
end QG.Scalar.Integration
