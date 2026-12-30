import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCompactCharge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitTruePrice
import QG.Scalar.Integration.Placement.RegisteredRadialGraph

/-! Receipt interpolation for one common compact signed exchange. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Spectral
open QG.Boson QG.Approximation QG.Oscillator QG.Witness QG.Scalar.Integration
open QG.Scalar.Fields QG.Scalar.Scattering

namespace QG.Scalar.Binding.ReceiptPrecursorCommonRate

open ReceiptPrecursorAxis (datedAxis axis_valid axis_unit lowerEdge_pos)
open ReceiptPrecursorCarrierChart (dated_exchange_difference)
open ReceiptPrecursorChargeRate (CarrierPowerTwo dated_receipt_power_two occupationCoordinates
  receipt_interpolate_fibres)
open ReceiptPrecursorCompactCharge (compact_receipt_power_two_large)
open ReceiptPrecursorCompactPair (canonical_shift exchange rawPairing)
open ReceiptPrecursorExchangeKernel (atomScale gaussianExchangeMoment)
open ReceiptPrecursorSwapComparison (exchangeSign local_signed_exchange)
open ReceiptPrecursorWeylRate (ShearColumnBound compactPositionAmp weyl_rate)

variable {c : Constants}

/-- The same local signed exchange supplies the common-input Hilbert estimate
and the compact shifted second moment used in receipt interpolation. -/
theorem common_receipt_exchange_rate {x : Realized c} (w : Field x) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b) (H : Harmonics)
    {θ : ℝ} (hθ : 0 < θ) (j : ℕ) {O : Hilbert} (B : Resolution 1 0)
    (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J)) :
    ∃ C ≥ (0 : ℝ), ∃ P > (0 : ℝ), ∃ Q ≥ (0 : ℝ),
      ∀ {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ}
      {l : Catch s R T a₁ a₂} (W : Swap x H l) (hR : 0 < R), 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR → ∀ hp : rawPairing c H hθ hR ≠ 0,
      let A₀ := physicalPlane A S b hx w (canonical_shift c H hθ hR hp)
      ∃ U : Unitary x.H x.H,
        unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
        Function.Involutive U ∧
        (∀ i v, U ((A₀.columns B J ht).V i v) =
          exchangeSign (-1) i • (A₀.columns B J ht).V (exchange i) v) ∧
        ∀ {v z : W.kit.H.E} {M N : ℝ} (budget : lp (fun _ : Fin l.count → ℕ => ℝ) 2),
        0 ≤ M → 0 ≤ N → CarrierPowerTwo x M N →
        Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z →
        (∀ i,
          let u := x.J.symm (occupationCoordinates W v i)
          ∃ z₁ κ, Graph ((S.fock c.hbar).energy.power 1) u z₁ ∧
            ShearColumnBound A S b (compactPositionAmp c H hθ hR) u κ ∧
            (1 + atomScale) ^ 2 * (‖(gVolume 1 (1 + 0))⁻¹‖ *
              ((C / R ^ j * (‖z₁‖ + ‖u‖) + 3 * κ) * 3 ^ (3 : ℕ)) *
              gaussianExchangeMoment 3) ≤ ‖budget i‖) →
        let a := datedAxis c H hR
        let ha := axis_valid H (lowerEdge_pos c hR)
        let hn := axis_unit H (lowerEdge_pos c hR)
        let v₁ := W.kit.split.left.pull (unitaryOp U) v
        let v₂ := W.kit.split.left.pull (unitaryOp (ReceiptPrecursor.fieldPrecursor x a ha hn)) v
        ∃ y₁ y₂, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ y₁ ∧
          Graph (ReceiptFreeCharge.ofSwap W).total.operator v₂ y₂ ∧
          ‖y₁ - y₂‖ ^ 2 ≤ ‖budget‖ *
            (2 * (2 + Q * M * N) * R ^ 14 * ‖z‖ + 2 * (P * M * N + 1) * R ^ 4 * ‖z‖) := by
  obtain ⟨C, hC, hWeyl⟩ := weyl_rate w A S b hx H hθ j
  obtain ⟨P, hP, hDated⟩ := dated_receipt_power_two x
  obtain ⟨Q, hQ, hCompact⟩ := compact_receipt_power_two_large w A S b hx H hθ B J ht
  refine ⟨C, hC, P, hP, Q, hQ, ?_⟩
  intro F s R T a₁ a₂ l W hR hlarge hmesh hpair hp
  dsimp only
  obtain ⟨U, hs, hi, hU⟩ := local_signed_exchange B J ht w A S b hx H hθ hR hp
  refine ⟨U, hs, hi, hU, ?_⟩
  intro v z M N budget hM hN hcarry hz hcolumns
  apply receipt_interpolate_fibres W U _ budget _
    (hCompact W hR hlarge hmesh hpair hp U hU hM hN hcarry hz)
    (hDated W hR hlarge hM hN hcarry hz)
  intro i
  obtain ⟨z₁, κ, hgraph, hwick, hbudget⟩ := hcolumns i
  let u := x.J.symm (occupationCoordinates W v i)
  have hκ : 0 ≤ κ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans hwick.scalar
  have h := dated_exchange_difference B J ht x H hR
    (physicalPlane A S b hx w (canonical_shift c H hθ hR hp)) U hU (x.J u) 3
    (C / R ^ j * (‖z₁‖ + ‖u‖) + 3 * κ) (by positivity)
    (hWeyl R hR hlarge hmesh hpair hp u z₁ κ hgraph hwick)
  dsimp only [u] at h
  rw [x.J.apply_symm_apply] at h
  exact h.trans hbudget

/-- Operator-norm control on the shifted energy graph at order two. -/
def PowerTwoBound {H : Hilbert} (E : Spectrum H) (U : Unitary H H) (C : ℝ) : Prop :=
  ∀ {v z : H.E}, Graph (E.power 2) v z → E.graphBound 2 (U v) (C * ‖z‖)

/-- Spectral transport by the installed energy map identifies the carrier
premise with the two order-two bounds on the ordinary Fock space. -/
theorem carrierPowerTwo_iff_fock (x : Realized c) (M N : ℝ) :
    CarrierPowerTwo x M N ↔
      PowerTwoBound x.F.energy (x.J.trans x.energyMap).symm M ∧
      PowerTwoBound x.F.energy (x.J.trans x.energyMap) N := by
  have hE := BindingTrueGraph.energyTransport x
  have ht (v z : x.H.E) := transportPower hE 2 v z
  constructor
  · intro h
    constructor
    · intro v z hz
      have hPhysical : Graph (x.D.energy.power 2) (x.energyMap.symm v) (x.energyMap.symm z) := by
        apply (ht _ _).mpr
        simpa only [LinearIsometryEquiv.apply_symm_apply] using hz
      simpa only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.norm_map] using h.toFock hPhysical
    · intro v z hz
      obtain ⟨y, hy, hyb⟩ := h.ofFock hz
      exact ⟨x.energyMap y, (ht _ _).mp hy, by simpa only [LinearIsometryEquiv.norm_map] using hyb⟩
  · rintro ⟨hM, hN⟩
    constructor
    · intro v z hz
      simpa only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map] using
        hM ((ht _ _).mp hz)
    · intro v z hz
      obtain ⟨y, hy, hyb⟩ := hN hz
      refine ⟨x.energyMap.symm y, (ht _ _).mpr ?_, by
        simpa only [LinearIsometryEquiv.norm_map] using hyb⟩
      simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using hy

/-- An order-two output estimate with input power at most two supplies a
same-order bound by the monotonicity of the shifted spectral powers. -/
theorem powerTwoBound_of_input_order {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    (U : Unitary H H) {q C : ℝ} (hq : q ≤ 2) (hC : 0 ≤ C)
    (h : ∀ v : (E.power q).domain, E.graphBound 2 (U v) (C * ‖E.power q v‖)) :
    PowerTwoBound E U C := by
  intro v z hz
  obtain ⟨y, hy, hyb⟩ := powerMono hE hq hz
  obtain ⟨w, hw, hwb⟩ := h ⟨v, hy.choose⟩
  rw [hy.choose_spec] at hwb
  exact ⟨w, hw, hwb.trans (mul_le_mul_of_nonneg_left hyb hC)⟩

/-- The registered physical choice already supplies the two installation
identities. The remaining supplier is the pair of order-two bounds on the
seven actual factors composed in `spectralChart` and its inverse. -/
theorem registered_carrierPowerTwo_iff {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) (M N : ℝ) :
    let x := finalCut F p o
    let U := MovingDigitTruePrice.spectralChart (registeredFactors F p o)
    CarrierPowerTwo x M N ↔ PowerTwoBound x.F.energy U.symm M ∧ PowerTwoBound x.F.energy U N := by
  dsimp only
  obtain ⟨⟨_, _, hAssigned⟩, _⟩ :=
    F.finalLaws.registeredAssignment p o (registeredFactors F p o) rfl rfl
  rw [carrierPowerTwo_iff_fock, MovingDigitTruePrice.assigned_spectralChart _ hAssigned]

open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders

/-- The registered radial product supplies both order-two radial bounds from its physical
end graph estimates. The two other bounds concern the composition of emission, occupied
placement, inverse clock rotation, binding, placement and regular maps in both directions.
-/
theorem registered_carrierPowerTwo_of_radialProduct {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    {B : Packets (finalCut F p o)} {A : CollisionData}
    (R : QG.Canonical.RadialProduct.Data B A (registeredFactors F p o))
    {out : Bool} (hEnds : R.EndGraphBounds out) :
    let x := finalCut F p o
    let f := registeredFactors F p o
    let V := ((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans
      f.binding).trans f.placement).trans f.regular
    PowerOrderOn x.F.energy V Set.univ 2 2 → PowerOrderOn x.F.energy V.symm Set.univ 2 2 →
    ∃ M ≥ (0 : ℝ), ∃ N ≥ (0 : ℝ), CarrierPowerTwo x M N := by
  intro x f V hV hVinv
  obtain ⟨hRadial, hRadialInv⟩ := registeredRadialProduct_power F p o R hEnds (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨N, hN, hForward⟩ := powerOrder_trans hV hRadial
  obtain ⟨M, hM, hReverse⟩ := powerOrder_trans hRadialInv hVinv
  refine ⟨M, hM, N, hN, (registered_carrierPowerTwo_iff F p o M N).mpr ?_⟩
  constructor
  · intro v z hz
    exact hReverse v (Set.mem_univ _) z hz
  · intro v z hz
    exact hForward v (Set.mem_univ _) z hz

end QG.Scalar.Binding.ReceiptPrecursorCommonRate
