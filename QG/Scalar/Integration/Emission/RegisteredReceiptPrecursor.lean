import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCarrierChart
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptEndpointBilling
import QG.Scalar.Integration.Placement.RegisteredClockOrbit
import QG.Canonical.BlackHoles.NativeExchange

/-! The compact receipt precursor on the original marked registered field. -/

noncomputable section

open MeasureTheory
open scoped ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Witness QG.Boson QG.Approximation
open QG.Oscillator QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Canonical QG.Canonical.ExchangeAdmission

namespace QG.Scalar.Integration

open QG.Scalar.Binding
open ReceiptPrecursorAxis (datedAxis axis_valid axis_unit lowerEdge_pos)
open ReceiptPrecursorCompactPair (canonical_shift rawPairing exchange exchange_action)
open ReceiptPrecursorSwapComparison (exchangeSign local_signed_exchange)
open ReceiptPrecursorCarrierChart (datedOrdinaryAction dated_exchange_difference)
open ReceiptPrecursorExchangeKernel (atomScale gaussianExchangeMoment)

set_option autoImplicit false

/-- The fixed Lebesgue Gaussian price for the norm comparison. -/
def receiptPrecursorPrice (m : ℕ) (ε : ℝ) : ℝ :=
  (1 + atomScale) ^ 2 * (‖(gVolume 1 (1 + 0))⁻¹‖ * (ε * 3 ^ m) * gaussianExchangeMoment m)

/-- The dated ordinary precursor on the physical carrier of a realized cut. -/
def datedReceiptPrecursor {c : Constants} (x : Realized c) (H : Harmonics)
    {R : ℝ} (hR : 0 < R) : Unitary x.H x.H :=
  ReceiptPrecursor.fieldPrecursor x (datedAxis c H hR)
    (axis_valid H (lowerEdge_pos c hR)) (axis_unit H (lowerEdge_pos c hR))

private theorem receiptPrecursor_storedDifference {K : Hilbert}
    (U V : Unitary K K) (hU : Function.Involutive U) (hV : Function.Involutive V)
    (u stored : K.E) {price remainder : ℝ}
    (hPrice : ‖U u - V u‖ ≤ price) (hRemainder : ‖u - stored‖ = remainder) :
    ‖U u - V stored‖ ≤ price + remainder ∧ ‖U.symm u - V.symm stored‖ ≤ price + remainder := by
  have hStored : ‖V u - V stored‖ = remainder := by
    rw [← map_sub V, V.norm_map, hRemainder]
  have hForward := (norm_sub_le_norm_sub_add_norm_sub (U u) (V u) (V stored)).trans
    (add_le_add hPrice hStored.le)
  have hReverse (T : Unitary K K) (hT : Function.Involutive T) (w : K.E) : T.symm w = T w :=
    T.injective ((T.apply_symm_apply w).trans (hT w).symm)
  refine ⟨hForward, ?_⟩
  rwa [hReverse U hU, hReverse V hV]

section Registered

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
  (q : CutPlan F.stopLaws P k) (o s : OperatingData completedHilbert)
  {C : RegisteredCollapseChoices F p o} (D : InstalledChoices C)

/-- The section of the original registered occupation at the original mark. -/
def registeredReceiptMarkedInput (i l : Bool) {R : ℝ} (hDate : C.A.first ≤ R)
    (v : Letters.E) : (finalCut F p o).H.E :=
  Canonical.BH.IdleLaw.actualAt C.A i hDate (Body.mark l * R ^ 3) v

/-- The estimate on the reached input and on its stored old-image comparison.
The registered strong sum and the exact discarded norm use the original
clock components at this same pulse, mark, radius and letter. -/
def RegisteredReceiptPrecursorComparison (H : Harmonics) {R : ℝ} (hR : 0 < R)
    (U : Unitary (finalCut F p o).H (finalCut F p o).H)
    (i l : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) (n : ℕ) (ε : ℝ) : Prop :=
  let x := finalCut F p o
  let y := stoppedCut F q s
  let u := registeredReceiptMarkedInput F p o i l hDate v
  let a : completedHilbert.E := y.J.symm u
  let b : completedHilbert.E := D.placement.oldImage.image a
  let stored := x.J (F.relative.map b)
  let V := datedReceiptPrecursor x H hR
  HasSum (fun j => Canonical.BH.IdleLaw.component D.placement C.A i hDate j
    (Body.mark l * R ^ 3) v) (F.relative.map b) ∧
  stored = y.J b ∧ ‖u - stored‖ = ‖a - b‖ ∧
  ‖U u - V u‖ ≤ receiptPrecursorPrice n ε ∧
  ‖U u - V stored‖ ≤ receiptPrecursorPrice n ε + ‖a - b‖ ∧
  ‖U.symm u - V.symm stored‖ ≤ receiptPrecursorPrice n ε + ‖a - b‖

set_option maxHeartbeats 800000 in
/-- Transport the dated precursor estimate without moving the input to a
new section. The stored comparison adds exactly the registered old-image
remainder. The reverse direction uses the two exact involutions. -/
theorem registeredReceiptPrecursorComparison_of_weyl {K : Hilbert}
    (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J))
    (H : Harmonics) {R : ℝ} (hR : 0 < R)
    (A : PlaneAction (finalCut F p o).H (1 + 0))
    (U : Unitary (finalCut F p o).H (finalCut F p o).H) (hInv : Function.Involutive U)
    (hU : ∀ j w, U ((A.columns B J ht).V j w) =
      exchangeSign (-1) j • (A.columns B J ht).V (exchange j) w)
    (i l : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hW : ∀ t,
      let x := finalCut F p o
      let u := registeredReceiptMarkedInput F p o i l hDate v
      ‖A.W t u - (datedOrdinaryAction x H hR).W t u‖ ≤ ε * (1 + ‖t‖) ^ n) :
    RegisteredReceiptPrecursorComparison F p q o s D H hR U i l hDate v n ε := by
  let x := finalCut F p o
  let y := stoppedCut F q s
  let time := Body.mark l * R ^ 3
  let u := registeredReceiptMarkedInput F p o i l hDate v
  let a : completedHilbert.E := y.J.symm u
  let b : completedHilbert.E := D.placement.oldImage.image a
  let stored := x.J (F.relative.map b)
  let V := datedReceiptPrecursor x H hR
  have hSum : HasSum (fun j => Canonical.BH.IdleLaw.component D.placement C.A i hDate j time v)
      (F.relative.map b) := (registeredClockOrbit F p q o s D i hDate time v).1
  have hCarrier : stored = y.J b := by
    have h := (registeredStoppedToFinal F p q o s b).1
    exact (congrArg x.J h).symm.trans (x.J.apply_symm_apply _)
  have hRemainder : ‖Sub.sub u stored‖ = ‖Sub.sub a b‖ :=
    (registeredClockOrbit F p q o s D i hDate time v).2
  have hReached : ‖U u - V u‖ ≤ receiptPrecursorPrice n ε :=
    dated_exchange_difference B J ht x H hR A U hU u n ε hε hW
  have hInvV : Function.Involutive V := ReceiptPrecursor.fieldPrecursor_involutive _ _ _ _
  exact ⟨hSum, hCarrier, hRemainder, hReached,
    receiptPrecursor_storedDifference U V hInv hInvV u stored hReached hRemainder⟩

set_option maxHeartbeats 1000000 in
/-- Choose the genuine compact, local swap before the pulse, mark, or
input vector. Both exchanged occupation columns carry the minus sign.
The Weyl estimate can then be supplied on each literal marked input. -/
theorem exists_registeredCompactPrecursor {K : Hilbert}
    (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J))
    (A : Shear c) (S : Sectors (finalCut F p o).H) (basis : WhiteBasis)
    (hBoundary : (finalCut F p o).θ.boundary = A.boundary S basis)
    (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hPair : rawPairing c H hθ hR ≠ 0) :
    let x := finalCut F p o
    let W := physicalPlane A S basis hBoundary (Fields.field F.finalLaws p o)
      (canonical_shift c H hθ hR hPair)
    let columns := W.columns B J ht
    ∃ U : Unitary x.H x.H,
      unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
      Function.Involutive U ∧
      (∀ w, U (columns.V 0 w) = -columns.V (fun _ => 2) w ∧
        U (columns.V (fun _ => 2) w) = -columns.V 0 w) ∧
      (∀ j w, U (columns.V j w) = exchangeSign (-1) j • columns.V (exchange j) w) ∧
      ∀ (i l : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) (n : ℕ) (ε : ℝ), 0 ≤ ε →
        (∀ t, let u := registeredReceiptMarkedInput F p o i l hDate v
          ‖W.W t u - (datedOrdinaryAction x H hR).W t u‖ ≤ ε * (1 + ‖t‖) ^ n) →
        RegisteredReceiptPrecursorComparison F p q o s D H hR U i l hDate v n ε := by
  intro x W columns
  obtain ⟨U, hLocal, hInv, hU⟩ := local_signed_exchange B J ht (Fields.field F.finalLaws p o)
    A S basis hBoundary H hθ hR hPair
  refine ⟨U, hLocal, hInv, ?_, hU, ?_⟩
  · intro w
    exact ⟨by simpa only [exchangeSign, eq_self, true_or, ite_true, exchange_action.1, neg_one_smul]
              using hU 0 w,
      by simpa only [exchangeSign, eq_self, or_true, ite_true, exchange_action.2.1, neg_one_smul]
              using hU (fun _ => 2) w⟩
  · intro i l hDate v n ε hε hW
    exact registeredReceiptPrecursorComparison_of_weyl F p q o s D B J ht H hR W U hInv hU
      i l hDate v n ε hε hW

/-- A separate energy-graph estimate for the two marked outputs controls the
energy component of their difference. The Hilbert component is supplied by
the Weyl comparison. -/
theorem registeredReceiptPrecursor_markedGraph
    (H : Harmonics) {R : ℝ} (hR : 0 < R)
    (U : Unitary (finalCut F p o).H (finalCut F p o).H)
    (i l : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) (n : ℕ) (ε : ℝ)
    (hComparison : RegisteredReceiptPrecursorComparison F p q o s D H hR U i l hDate v n ε)
    {a b : (finalCut F p o).H.E} {δ : ℝ}
    (hU : Graph (finalCut F p o).D.energy.operator
      (U (registeredReceiptMarkedInput F p o i l hDate v)) a)
    (hV : Graph (finalCut F p o).D.energy.operator
      (datedReceiptPrecursor (finalCut F p o) H hR (registeredReceiptMarkedInput F p o i l hDate v)) b)
    (hEnergy : ‖a - b‖ ≤ δ) :
    let u := registeredReceiptMarkedInput F p o i l hDate v
    let V := datedReceiptPrecursor (finalCut F p o) H hR
    Graph (finalCut F p o).D.energy.operator (U u - V u) (a - b) ∧
      ‖U u - V u‖ + ‖a - b‖ ≤ receiptPrecursorPrice n ε + δ := by
  exact ⟨graphMem.mpr ((finalCut F p o).D.energy.operator.graph.sub_mem
    (graphMem.mp hU) (graphMem.mp hV)), add_le_add hComparison.2.2.2.1 hEnergy⟩

/-- On the selected marked stock, a finite joint receipt bill uses the same
field input and both reduced endpoint energies. -/
theorem registeredReceiptPrecursor_markedBill_iff
    {barrier : Barrier} {span : Body.Span barrier} {R T a b : ℝ}
    {L : Body.Catch span R T a b} {H : Harmonics}
    (W : Body.Swap (finalCut F p o) H L) (Q : FreeCharge W)
    (U : Unitary (finalCut F p o).H (finalCut F p o).H)
    (i l : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) (physical : Bool)
    (hNorm : ‖U (registeredReceiptMarkedInput F p o i l hDate v)‖ = 1)
    {ρ : State (finalCut F p o).H} {τ : State W.kit.equipment}
    (hρ : VectorInput W.kit.split.left.pull
      (W.finish physical (U (registeredReceiptMarkedInput F p o i l hDate v))) ρ)
    (hτ : VectorInput W.kit.split.right.pull
      (W.finish physical (U (registeredReceiptMarkedInput F p o i l hDate v))) τ) :
    let u := U (registeredReceiptMarkedInput F p o i l hDate v)
    FiniteBill W Q physical u ↔ Integrable id ((finalCut F p o).D.energy.law u) ∧
      ρ.mean (finalCut F p o).D.energy ≠ ⊤ ∧ τ.mean W.kit.A ≠ ⊤ :=
  ReceiptEndpointBilling.finiteBill_iff W Q physical hNorm hρ hτ

/-- Retain the native loaded and blank paid receipts on the actual marked
stock after applying the selected precursor. The native paid operation is
an independent premise on that precise stock and the original rule. -/
theorem registeredReceiptPrecursor_markedGrant
    {barrier : Barrier} {span : Body.Span barrier} {R T a b : ℝ}
    {L : Body.Catch span R T a b} {H : Harmonics}
    (W : Body.Swap (finalCut F p o) H L) (U : Unitary (finalCut F p o).H (finalCut F p o).H)
    (i l : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) (physical : Bool)
    (command : Admission.Command) (load : Native.Index (finalCut F p o) → (finalCut F p o).H.E)
    (pressure : Op (finalCut F p o).H)
    (hPaid : NativeExchange.Installed W physical D.rule command
      (U (registeredReceiptMarkedInput F p o i l hDate v)) load pressure) :
    Granted W (U (registeredReceiptMarkedInput F p o i l hDate v)) pressure physical
      (D.rule.grant command) := NativeExchange.Installed.granted W physical hPaid

end Registered

end QG.Scalar.Integration
