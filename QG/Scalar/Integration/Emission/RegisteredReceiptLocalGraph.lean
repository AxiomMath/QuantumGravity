import QG.Scalar.Integration.Emission.RegisteredReceiptCaughtBudgets
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptLocalBranchGraph

/-! The shifted price on the actual compact-minus-dated receipt graph. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Witness QG.Boson QG.Approximation
open QG.Oscillator QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Integration

open QG.Scalar.Binding
open ReceiptLocalBranchGraph
open ReceiptNonradialCarrier (receipt_difference_power_two_iff_fibres
  ordinary_fibre_power_one_of_transfer)
open ReceiptCaughtBudgets (WickSquareReadings input_power_two_of_reduced_fourth aggregate_weyl_budget)
open ReceiptPrecursorAxis (datedAxis axis_valid axis_unit lowerEdge_pos)
open ReceiptPrecursorChargeRate (occupationCoordinates)
open ReceiptPrecursorCarrierChart (datedOrdinaryAction dated_exchange_difference)
open ReceiptPrecursorCompactPair (rawPairing canonical_shift exchange)
open ReceiptPrecursorSwapComparison (exchangeSign local_signed_exchange)
open ReceiptPrecursorWeylRate (ShearColumnBound compactPositionAmp weyl_rate)
open private receipt_hilbert_difference from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptNonradialCarrier
open private midpoint from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate
open private gaussianFactor_nonneg from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtBudgets

set_option autoImplicit false

section Local

variable {c : Constants} {x : Realized c} {barrier : Barrier} {span : Body.Span barrier}
  {R T a b : ℝ} {L : Body.Catch span R T a b} {H : Harmonics}

/-- An order-two bound on the exact signed difference can come from its
physical fibres, the transported paired Weyl vectors, or their ordinary
graphs with a return tested on each completed signed difference. -/
inductive CaughtReceiptDifference (W : Body.Swap x H L) (hR : 0 < R)
    (plane : PlaneAction x.H (1 + 0)) (U : Unitary x.H x.H) (v : W.kit.H.E) : ℝ → Prop where
  | fibres {B : ℝ} (out : lp (fun _ : Fin L.count → ℕ => x.H.E) 2)
      (graphs : ∀ i, let u := occupationCoordinates W v i
        Graph (x.D.energy.mult (fun e => powerSymbol 2 (e + c.mass * L.charge i)))
          (U u - datedReceiptPrecursor x H hR u) (out i))
      (bound : ‖out‖ ≤ B) : CaughtReceiptDifference W hR plane U v B
  | transported (m : ℕ) (budget : lp (fun _ : Fin L.count → ℕ => ℝ) 2)
      (weyl : ∀ i t, let u := occupationCoordinates W v i
        (spectralFibre W i).graphBound 2
          (x.energyMap (plane.W t u - (datedOrdinaryAction x H hR).W t u))
          (‖budget i‖ * (1 + ‖t‖) ^ m)) :
      CaughtReceiptDifference W hR plane U v (exchangeGraphFactor m * ‖budget‖)
  | returned (m : ℕ) (budget : lp (fun _ : Fin L.count → ℕ => ℝ) 2) {N : ℝ}
      (hN : 0 ≤ N)
      (weyl : ∀ i t, let u := occupationCoordinates W v i
        (spectralFibre W i).graphBound 2
          (x.J.symm (plane.W t u - (datedOrdinaryAction x H hR).W t u))
          (‖budget i‖ * (1 + ‖t‖) ^ m))
      (physicalReturn : ∀ i w, let u := occupationCoordinates W v i
        let diff := U u - datedReceiptPrecursor x H hR u
        Graph ((spectralFibre W i).power 2) (x.J.symm diff) w →
        (spectralFibre W i).graphBound 2 (x.energyMap diff) (N * ‖w‖)) :
      CaughtReceiptDifference W hR plane U v (N * exchangeGraphFactor m * ‖budget‖)

theorem caughtReceiptDifference_graph (W : Body.Swap x H L) (hR : 0 < R)
    {K : Hilbert} (D : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (ht : Total (ket one_pos D J)) (plane : PlaneAction x.H (1 + 0)) (U : Unitary x.H x.H)
    (hU : ∀ i v, U ((plane.columns D J ht).V i v) =
      exchangeSign (-1) i • (plane.columns D J ht).V (exchange i) v)
    {v : W.kit.H.E} {B : ℝ} (h : CaughtReceiptDifference W hR plane U v B) :
    (ReceiptFreeCharge.ofSwap W).total.graphBound 2
      (W.kit.split.left.pull (unitaryOp U) v -
        W.kit.split.left.pull (unitaryOp (datedReceiptPrecursor x H hR)) v) B := by
  cases h with
  | fibres out graphs bound =>
    exact (receipt_difference_power_two_iff_fibres W U _ v _).mpr ⟨out, graphs, bound⟩
  | transported m budget weyl =>
    exact receipt_difference_graph_of_weyl W hR D J ht plane U hU v m budget weyl
  | returned m budget hN weyl physicalReturn =>
    exact receipt_difference_graph_of_ordinary_weyl_return W hR D J ht plane U hU v m
      budget weyl hN physicalReturn

/-- Preserve the shifted first-order estimate. A first-order endpoint and the order-two
difference suffice to produce both shifted endpoint graphs. -/
theorem receipt_shifted_of_local_difference (W : Body.Swap x H L)
    {v₁ v₂ : W.kit.H.E} {B : ℝ}
    (anchor : (∃ y, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ y) ∨
      (∃ y, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₂ y))
    (hDiff : (ReceiptFreeCharge.ofSwap W).total.graphBound 2 (v₁ - v₂) B) :
    ∃ y₁ y₂, Graph ((ReceiptFreeCharge.ofSwap W).total.power 1) v₁ y₁ ∧
      Graph ((ReceiptFreeCharge.ofSwap W).total.power 1) v₂ y₂ ∧
      ‖y₁ - y₂‖ ^ 2 ≤ ‖v₁ - v₂‖ * B := by
  let E := (ReceiptFreeCharge.ofSwap W).total
  obtain ⟨z, hz, hzB⟩ := hDiff
  obtain ⟨g, hg, hgB⟩ := midpoint (ReceiptFreeCharge.ofSwap W).nonnegative hz
  have hPrice := hgB.trans (mul_le_mul_of_nonneg_left hzB (norm_nonneg _))
  rcases anchor with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hw' := (powerOne E v₁ w).mpr hw
    refine ⟨w + v₁, w + v₁ - g, hw', ?_, ?_⟩
    · simpa only [sub_sub_cancel] using graphSub hw' hg
    · simpa only [sub_sub_cancel] using hPrice
  · have hw' := (powerOne E v₂ w).mpr hw
    have hZero : Graph (E.power 1) 0 0 := graphMem.mpr (E.power 1).graph.zero_mem
    refine ⟨g + (w + v₂), w + v₂, ?_, hw', ?_⟩
    · simpa only [zero_sub, sub_neg_eq_add, sub_add_cancel] using graphSub hg (graphSub hZero hw')
    · simpa only [add_sub_cancel_right] using hPrice

/-- Only the first ordinary order on the attained caught columns is
needed for the unchanged Hilbert comparison. -/
def CaughtReceiptFirstTransfer (W : Body.Swap x H L) (v : W.kit.H.E) (M : ℝ) : Prop :=
  ∀ i w, let u := occupationCoordinates W v i
    Graph (x.D.energy.power (lateInverseOrder 1)) u w →
    x.F.energy.graphBound 1 (x.J.symm u) (M * ‖w‖)

/-- With the optional dated anchor, return only the actual ordinary
dated columns to the first physical order. -/
def CaughtReceiptDatedReturn (W : Body.Swap x H L) (hR : 0 < R)
    (v : W.kit.H.E) (N : ℝ) : Prop :=
  let a := datedAxis c H hR
  let ha := axis_valid H (lowerEdge_pos c hR)
  let hn := axis_unit H (lowerEdge_pos c hR)
  ∀ i w, let u := occupationCoordinates W v i
    Graph (x.F.energy.power 2) (ReceiptPrecursor.precursor x.F a ha hn (x.J.symm u)) w →
    x.D.energy.graphBound 1 (datedReceiptPrecursor x H hR u) (N * ‖w‖)

end Local

section Registered

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
  (o : OperatingData completedHilbert) {C : RegisteredCollapseChoices F p o}

local notation "x" => finalCut F p o

open Set (univ)

/-- The optional dated anchor uses the higher reached field moment only
on the actual registered catch and the supplied first-order return. -/
theorem registeredReceipt_datedFirst_of_moment
    {barrier : Barrier} {span : Body.Span barrier} {R a b : ℝ} {H : Harmonics}
    (i l : Bool) {L : Body.Catch span R (Body.mark l) a b} (W : Body.Swap x H L)
    (U : Unitary (x).H (x).H) (hR : 0 < R) (hLarge : 1 ≤ R)
    (hDate : C.A.first ≤ R) (v : Letters.E)
    (routing : LateInverseRouting (elementaryBoundary c).boundary.fock.energy F.binding.map.symm
      F.clockRotation.map F.occupied.map.symm F.emission.map.symm)
    (principal : PowerOrderOn (elementaryBoundary c).boundary.fock.energy (principalInverse F)
      univ (lateInverseOrder 2) (lateInverseOrder 2)) :
    let u := registeredReceiptCaughtInput F p o i l W true U hDate v
    ∀ {z : W.kit.H.E}, Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) u z →
    ∀ {ρ : State (x).H}, VectorInput W.kit.split.left.pull u ρ →
    ∀ {B N : ℝ}, 0 ≤ B → 0 ≤ N →
    Integrable (fun e => (1 + e) ^ (20 / 3 : ℝ)) (stateLaw ρ (x).D.energy) →
    (∫ e, (1 + e) ^ (20 / 3 : ℝ) ∂stateLaw ρ (x).D.energy) ≤ B ^ 2 →
    CaughtReceiptDatedReturn W hR u N →
    ∃ w, Graph (ReceiptFreeCharge.ofSwap W).total.operator
      (W.kit.split.left.pull (unitaryOp (datedReceiptPrecursor x H hR)) u) w := by
  intro u z hz ρ hρ B N hB hN hInt hMoment hReturn
  obtain ⟨M, _, supply⟩ := finalCut_caught_ordinary_two_of_field_moment F p o routing principal
  obtain ⟨y, hy, _⟩ := supply W hρ hB hInt hMoment
  exact dated_first_graph_of_reached_return W hR hLarge hz y hy hN hReturn

set_option maxHeartbeats 2500000 in
/-- The compact exchange, with the same Hilbert price at both marks. The first endpoint and
actual signed difference supply its shifted price. -/
theorem exists_registeredReceiptLocalGraphRate {K : Hilbert}
    (q : CutPlan F.stopLaws P k) (s : OperatingData completedHilbert) (D : InstalledChoices C)
    (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J))
    (A : Shear c) (S : Sectors (x).H) (basis : WhiteBasis)
    (hBoundary : (x).θ.boundary = A.boundary S basis)
    (H : Harmonics) {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    ∃ cW ≥ (0 : ℝ), ∀ {R : ℝ} (hR : 0 < R), 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR → ∀ hp : rawPairing c H hθ hR ≠ 0,
      let plane := physicalPlane A S basis hBoundary (Fields.field F.finalLaws p o)
        (canonical_shift c H hθ hR hp)
      ∃ U : Unitary (x).H (x).H,
        unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
        Function.Involutive U ∧
        (∀ n u, U ((plane.columns B J ht).V n u) =
          exchangeSign (-1) n • (plane.columns B J ht).V (exchange n) u) ∧
        (∀ (i l : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) (z : (x).H.E) (κ : ℝ),
          let u := (x).J.symm (registeredReceiptMarkedInput F p o i l hDate v)
          Graph ((S.fock c.hbar).energy.power 1) u z →
          ShearColumnBound A S basis (compactPositionAmp c H hθ hR) u κ →
          RegisteredReceiptPrecursorComparison F p q o s D H hR U i l hDate v 3
            (cW / R ^ j * (‖z‖ + ‖u‖) + 3 * κ)) ∧
        ∀ {barrier : Barrier} {span : Body.Span barrier} {a b : ℝ}
          {L : ∀ l : Bool, Body.Catch span R (Body.mark l) a b} (W : ∀ l, Body.Swap x H (L l))
          (i : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) {M : ℝ}, 0 ≤ M →
          let E := fun l => (ReceiptFreeCharge.ofSwap (W l)).total
          let u := fun l => registeredReceiptCaughtInput F p o i l (W l) true U hDate v
          let f := compactPositionAmp c H hθ hR
          let u₁ := fun l => (W l).kit.split.left.pull (unitaryOp U) (u l)
          let u₂ := fun l => (W l).kit.split.left.pull (unitaryOp (datedReceiptPrecursor x H hR)) (u l)
          ∀ (ρ : Bool → State (x).H) (σ : ∀ l, State (W l).kit.equipment)
            {D₄ E₄ q₀ r₀ G : Bool → ℝ},
          (∀ l, VectorInput (W l).kit.split.left.pull (u l) (ρ l)) →
          (∀ l, VectorInput (W l).kit.split.right.pull (u l) (σ l)) →
          (∀ l, Integrable (fun e => (1 + e) ^ (4 : ℕ)) (stateLaw (ρ l) (x).D.energy)) →
          (∀ l, Integrable (fun e => (1 + e) ^ (4 : ℕ)) (stateLaw (σ l) (W l).kit.A)) →
          (∀ l, (∫ e, (1 + e) ^ (4 : ℕ) ∂stateLaw (ρ l) (x).D.energy) ≤ D₄ l) →
          (∀ l, (∫ e, (1 + e) ^ (4 : ℕ) ∂stateLaw (σ l) (W l).kit.A) ≤ E₄ l) →
          (∀ l, CaughtReceiptFirstTransfer (W l) (u l) M) →
          (∀ l, WickSquareReadings (W l) A S basis f (u l) (q₀ l) (r₀ l)) →
          (∀ l, CaughtReceiptDifference (W l) hR plane U (u l) (G l)) →
          (∀ l z, Graph ((E l).power 2) (u l) z →
            (∃ w, Graph (E l).operator (u₁ l) w) ∨ (∃ w, Graph (E l).operator (u₂ l) w)) →
          ∀ l,
            let price := registeredReceiptCaughtPrice A f (cW / R ^ j) M (D₄ l) (E₄ l) (q₀ l) (r₀ l)
            ‖u₁ l - u₂ l‖ ≤ price ∧ ∃ y₁ y₂,
              Graph ((E l).power 1) (u₁ l) y₁ ∧ Graph ((E l).power 1) (u₂ l) y₂ ∧
              ‖y₁ - y₂‖ ^ 2 ≤ price * G l := by
  let w := Fields.field F.finalLaws p o
  obtain ⟨cW, hC, hWeyl⟩ := weyl_rate w A S basis hBoundary H hθ j
  refine ⟨cW, hC, ?_⟩
  intro R hR hLarge hMesh hPair hp plane
  obtain ⟨U, hSupport, hInv, hSigned⟩ :=
    local_signed_exchange B J ht w A S basis hBoundary H hθ hR hp
  refine ⟨U, hSupport, hInv, hSigned, ?_, ?_⟩
  · intro i l hDate v z κ u hz hWick
    have hκ : 0 ≤ κ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hWick.scalar
    apply registeredReceiptPrecursorComparison_of_weyl F p q o s D B J ht H hR _ U hInv hSigned
      i l hDate v 3 _ (by positivity)
    intro t
    have h := hWeyl R hR hLarge hMesh hPair hp u z κ hz hWick t
    dsimp only [u] at h
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  · intro barrier span a b L W i hDate v M hM E u f u₁ u₂ ρ σ D₄ E₄ q₀ r₀ G
      hρ hσ hField hEquip hFieldBound hEquipBound hTo hWick hDiff anchor l price
    obtain ⟨z, hz, hzBound⟩ := input_power_two_of_reduced_fourth (W l) (hρ l) (hσ l)
      (hField l) (hEquip l) (hFieldBound l) (hEquipBound l)
    have hzPrice : ‖z‖ ≤ Real.sqrt (8 * (D₄ l + E₄ l)) :=
      (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hzBound)).mpr hzBound
    obtain ⟨y, hy, hyNorm⟩ := ordinary_fibre_power_one_of_transfer (W l) A S basis hBoundary hM
      (hTo l) hz
    obtain ⟨wick, hq, hr⟩ := hWick l
    have hd : 0 ≤ cW / R ^ j := by positivity
    obtain ⟨budget, hColumns, hBudget⟩ := aggregate_weyl_budget (W l) A S basis f hd y hy wick
    have hHilbert : ‖u₁ l - u₂ l‖ ≤ ‖budget‖ := by
      apply receipt_hilbert_difference (W l) U (datedReceiptPrecursor x H hR) budget
      intro n
      obtain ⟨z₁, κ, hFock, hW, hBound⟩ := hColumns n
      let ξ := (x).J.symm (occupationCoordinates (W l) (u l) n)
      have hκ : 0 ≤ κ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hW.scalar
      have h := dated_exchange_difference B J ht x H hR plane U hSigned ((x).J ξ) 3
        (cW / R ^ j * (‖z₁‖ + ‖ξ‖) + 3 * κ) (by positivity)
        (hWeyl R hR hLarge hMesh hPair hp ξ z₁ κ hFock hW)
      dsimp only [ξ] at h
      rw [LinearIsometryEquiv.apply_symm_apply] at h
      exact h.trans hBound
    have hPrice : ‖u₁ l - u₂ l‖ ≤ price := hHilbert.trans (hBudget.trans (by
      have hyBound := hyNorm.trans (mul_le_mul_of_nonneg_left hzPrice hM)
      have hqNorm : ‖wick.quadratic‖ = Real.sqrt (q₀ l) := by
        rw [← hq, Real.sqrt_sq (norm_nonneg _)]
      have hrNorm : ‖wick.linear‖ = Real.sqrt (r₀ l) := by
        rw [← hr, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [price, registeredReceiptCaughtPrice]
      rw [(hρ l).1, hqNorm, hrNorm, mul_one]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hyBound _) hd) _)
        gaussianFactor_nonneg))
    have hPair := caughtReceiptDifference_graph (W l) hR B J ht plane U hSigned (hDiff l)
    obtain ⟨y₁, y₂, hy₁, hy₂, hCharge⟩ :=
      receipt_shifted_of_local_difference (W l) (anchor l z hz) hPair
    have hG : 0 ≤ G l := (norm_nonneg _).trans hPair.choose_spec.2
    exact ⟨hPrice, y₁, y₂, hy₁, hy₂, hCharge.trans (mul_le_mul_of_nonneg_right hPrice hG)⟩

end Registered

end QG.Scalar.Integration
