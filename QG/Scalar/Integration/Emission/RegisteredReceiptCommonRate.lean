import QG.Scalar.Integration.Emission.RegisteredReceiptPrecursor
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCommonRate

/-! The compact and dated precursor on the literal marked receipt carrier. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Witness QG.Boson QG.Approximation
open QG.Oscillator QG.Recognition QG.Spectral QG.Canonical QG.Scalar.Fields

namespace QG.Scalar.Integration

open QG.Scalar.Binding
open ReceiptPrecursorAxis (axis_valid axis_unit datedAxis lowerEdge_pos)
open ReceiptPrecursorCompactPair (canonical_shift exchange rawPairing)
open ReceiptPrecursorSwapComparison (exchangeSign local_signed_exchange)
open ReceiptPrecursorCarrierChart (datedOrdinaryAction dated_exchange_difference)
open ReceiptPrecursorWeylRate (ShearColumnBound compactPositionAmp weyl_rate)
open ReceiptPrecursorChargeRate (occupationCoordinates dated_receipt_power_two)
open ReceiptPrecursorCompactCharge (compact_receipt_power_two_large)
open ReceiptPrecursorCommonRate (PowerTwoBound registered_carrierPowerTwo_iff)
open private left_coordinates from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate

set_option autoImplicit false

section Interpolation

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Body.Span F}
  {R T a₁ a₂ : ℝ} {L : Body.Catch s R T a₁ a₂} {H : Harmonics}

/-- Keep the receipt norm estimate and the shifted midpoint of the same
two outputs in the original apparatus occupation coordinates. -/
theorem receipt_shifted_interpolate_fibres (W : Body.Swap x H L) (U V : Unitary x.H x.H)
    {v : W.kit.H.E} (budget : lp (fun _ : Fin L.count → ℕ => ℝ) 2) {B₁ B₂ : ℝ}
    (h : ∀ j, ‖U (occupationCoordinates W v j) - V (occupationCoordinates W v j)‖ ≤
      ‖budget j‖)
    (h₁ : (ReceiptFreeCharge.ofSwap W).total.graphBound 2
      (W.kit.split.left.pull (unitaryOp U) v) B₁)
    (h₂ : (ReceiptFreeCharge.ofSwap W).total.graphBound 2
      (W.kit.split.left.pull (unitaryOp V) v) B₂) :
    let E := (ReceiptFreeCharge.ofSwap W).total
    let v₁ := W.kit.split.left.pull (unitaryOp U) v
    let v₂ := W.kit.split.left.pull (unitaryOp V) v
    ‖v₁ - v₂‖ ≤ ‖budget‖ ∧ ∃ y₁ y₂,
      Graph (E.power 1) v₁ y₁ ∧ Graph (E.power 1) v₂ y₂ ∧
      ‖y₁ - y₂‖ ^ 2 ≤ ‖budget‖ * (B₁ + B₂) := by
  intro E v₁ v₂
  let A := occupationCoordinates W
  have hnorm : ‖v₁ - v₂‖ ≤ ‖budget‖ := by
    rw [← A.norm_map (v₁ - v₂)]
    apply lp.norm_mono (by norm_num)
    intro j
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    change ‖ReceiptFreeCharge.coordinates W.kit.split _ (W.kit.split.left.pull (unitaryOp U) v) j -
      ReceiptFreeCharge.coordinates W.kit.split _ (W.kit.split.left.pull (unitaryOp V) v) j‖ ≤ _
    rw [left_coordinates, left_coordinates]
    exact h j
  obtain ⟨z₁, hz₁, hB₁⟩ := h₁
  obtain ⟨z₂, hz₂, hB₂⟩ := h₂
  have hE : E.nonnegative := (ReceiptFreeCharge.ofSwap W).nonnegative
  have midpoint {w z : W.kit.H.E} (hz : Graph (E.power 2) w z) :
      ∃ y, Graph (E.power 1) w y ∧ ‖y‖ ^ 2 ≤ ‖w‖ * ‖z‖ := by
    simpa only [zero_add, show (2 : ℝ) / 2 = 1 by norm_num] using
      powerMidpoint hE (show (0 : ℝ) ≤ 2 by norm_num) ((powerZero E w w).mpr rfl) hz
  obtain ⟨y₁, hy₁, _⟩ := midpoint hz₁
  obtain ⟨y₂, hy₂, _⟩ := midpoint hz₂
  obtain ⟨y, hy, hyB⟩ := midpoint (graphSub hz₁ hz₂)
  rw [graphUnique hy (graphSub hy₁ hy₂)] at hyB
  exact ⟨hnorm, y₁, y₂, hy₁, hy₂, hyB.trans (mul_le_mul hnorm
    ((norm_sub_le _ _).trans (add_le_add hB₁ hB₂)) (norm_nonneg _) (norm_nonneg _))⟩

end Interpolation

section Registered

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
  (q : CutPlan F.stopLaws P k) (o s : OperatingData completedHilbert)
  {C : RegisteredCollapseChoices F p o} (D : InstalledChoices C)

local notation "x" => finalCut F p o

/-- Use the original caught receipt on the actual marked occupied vector.
The apparatus, basis and choice of physical Wick phase come from the swap. -/
def registeredReceiptCaughtInput
    {barrier : Barrier} {span : Body.Span barrier} {R a b : ℝ}
    {H : Harmonics} (i l : Bool) {L : Body.Catch span R (Body.mark l) a b}
    (W : Body.Swap x H L) (physical : Bool) (prepare : Unitary (x).H (x).H)
    (hDate : C.A.first ≤ R) (v : Letters.E) : W.kit.H.E :=
  W.finish physical (prepare (registeredReceiptMarkedInput F p o i l hDate v))

set_option maxHeartbeats 1800000 in
/-- The common localized exchange controls the uncaught marked field and the first shifted
charge of the two field-leg outputs on the caught chart. The actual chart transfers, input
graph and caught Wick budget are supplied on their original operators. -/
theorem exists_registeredReceiptCommonRate {K : Hilbert}
    (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J))
    (A : Shear c) (S : Sectors (x).H) (basis : WhiteBasis)
    (hBoundary : (x).θ.boundary = A.boundary S basis)
    (H : Harmonics) {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    ∃ cW ≥ (0 : ℝ), ∃ cD > (0 : ℝ), ∃ cC ≥ (0 : ℝ),
      ∀ {R : ℝ} (hR : 0 < R), 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR → ∀ hp : rawPairing c H hθ hR ≠ 0,
      let plane := physicalPlane A S basis hBoundary (Fields.field F.finalLaws p o)
        (canonical_shift c H hθ hR hp)
      let chart := MovingDigitTruePrice.spectralChart (registeredFactors F p o)
      ∃ U : Unitary (x).H (x).H,
        unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
        Function.Involutive U ∧
        (∀ n u, U ((plane.columns B J ht).V n u) =
          exchangeSign (-1) n • (plane.columns B J ht).V (exchange n) u) ∧
        (∀ (i l : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) (z₁ : (x).H.E) (κ : ℝ),
          let u := (x).J.symm (registeredReceiptMarkedInput F p o i l hDate v)
          Graph ((S.fock c.hbar).energy.power 1) u z₁ →
          ShearColumnBound A S basis (compactPositionAmp c H hθ hR) u κ →
          RegisteredReceiptPrecursorComparison F p q o s D H hR U i l hDate v 3
            (cW / R ^ j * (‖z₁‖ + ‖u‖) + 3 * κ)) ∧
        ∀ (i l : Bool) {barrier : Barrier} {span : Body.Span barrier} {a b : ℝ}
        {L : Body.Catch span R (Body.mark l) a b} (W : Body.Swap x H L)
        (physical : Bool) (prepare : Unitary (x).H (x).H)
        (hDate : C.A.first ≤ R) (v : Letters.E) {M N : ℝ}, 0 ≤ M → 0 ≤ N →
        PowerTwoBound (x).F.energy chart.symm M → PowerTwoBound (x).F.energy chart N →
        let E := (ReceiptFreeCharge.ofSwap W).total
        let u := registeredReceiptCaughtInput F p o i l W physical prepare hDate v
        ∀ (z : W.kit.H.E) (budget : lp (fun _ : Fin L.count → ℕ => ℝ) 2),
        Graph (E.power 2) u z →
        (∀ n,
          let ξ := (x).J.symm (occupationCoordinates W u n)
          ∃ z₁ κ, Graph ((S.fock c.hbar).energy.power 1) ξ z₁ ∧
            ShearColumnBound A S basis (compactPositionAmp c H hθ hR) ξ κ ∧
            receiptPrecursorPrice 3 (cW / R ^ j * (‖z₁‖ + ‖ξ‖) + 3 * κ) ≤ ‖budget n‖) →
        let u₁ := W.kit.split.left.pull (unitaryOp U) u
        let u₂ := W.kit.split.left.pull (unitaryOp (datedReceiptPrecursor x H hR)) u
        ‖u₁ - u₂‖ ≤ ‖budget‖ ∧ ∃ y₁ y₂,
          Graph (E.power 1) u₁ y₁ ∧ Graph (E.power 1) u₂ y₂ ∧
          ‖y₁ - y₂‖ ^ 2 ≤ ‖budget‖ *
            (2 * (2 + cC * M * N) * R ^ 14 * ‖z‖ + 2 * (cD * M * N + 1) * R ^ 4 * ‖z‖) := by
  let w := Fields.field F.finalLaws p o
  obtain ⟨cW, hC, hWeyl⟩ := weyl_rate w A S basis hBoundary H hθ j
  obtain ⟨cD, hD, hDated⟩ := dated_receipt_power_two x
  obtain ⟨cC, hC', hCompact⟩ := compact_receipt_power_two_large w A S basis hBoundary H hθ B J ht
  refine ⟨cW, hC, cD, hD, cC, hC', ?_⟩
  intro R hR hlarge hmesh hpair hp
  dsimp only
  obtain ⟨U, hSupport, hInv, hU⟩ := local_signed_exchange B J ht w A S basis hBoundary H hθ hR hp
  refine ⟨U, hSupport, hInv, hU, ?_, ?_⟩
  · intro i l hDate v z₁ κ hGraph hWick
    let u := (x).J.symm (registeredReceiptMarkedInput F p o i l hDate v)
    have hκ : 0 ≤ κ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hWick.scalar
    apply registeredReceiptPrecursorComparison_of_weyl F p q o s D B J ht H hR _ U hInv hU
      i l hDate v 3 _ (by positivity)
    intro t
    have h := hWeyl R hR hlarge hmesh hpair hp u z₁ κ hGraph hWick t
    dsimp only [u] at h
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  · intro i l barrier span a b L W physical prepare hDate v M N hM hN hTo hFrom z budget hGraph hColumns
    let u := registeredReceiptCaughtInput F p o i l W physical prepare hDate v
    have hCarrier := (registered_carrierPowerTwo_iff F p o M N).mpr ⟨hTo, hFrom⟩
    apply receipt_shifted_interpolate_fibres W U _ budget _
      (hCompact W hR hlarge hmesh hpair hp U hU hM hN hCarrier hGraph)
      (hDated W hR hlarge hM hN hCarrier hGraph)
    intro n
    obtain ⟨z₁, κ, hFock, hWick, hBudget⟩ := hColumns n
    let ξ := (x).J.symm (occupationCoordinates W u n)
    have hκ : 0 ≤ κ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hWick.scalar
    have h := dated_exchange_difference B J ht x H hR _ U hU ((x).J ξ) 3
      (cW / R ^ j * (‖z₁‖ + ‖ξ‖) + 3 * κ) (by positivity)
      (hWeyl R hR hlarge hmesh hpair hp ξ z₁ κ hFock hWick)
    dsimp only [ξ] at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.trans hBudget

end Registered

end QG.Scalar.Integration
