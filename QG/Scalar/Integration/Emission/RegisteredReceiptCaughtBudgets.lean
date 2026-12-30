import QG.Scalar.Integration.Emission.RegisteredReceiptCommonRate
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtBudgets

/-! The binding budgets on both of the original marked caught inputs. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Witness QG.Boson QG.Approximation
open QG.Oscillator QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Integration

open QG.Scalar.Binding
open ReceiptCaughtBudgets (ReachedReceiptLaws WickSquareReadings gaussianFactor
  input_power_two_of_reduced_fourth ordinary_fibre_power_one aggregate_weyl_budget)
open ReceiptPrecursorChargeRate (occupationCoordinates)
open ReceiptPrecursorCommonRate (PowerTwoBound registered_carrierPowerTwo_iff)
open ReceiptPrecursorCompactPair (rawPairing canonical_shift exchange)
open ReceiptPrecursorSwapComparison (exchangeSign)
open ReceiptPrecursorWeylRate (ShearColumnBound compactPositionAmp)
open private gaussianFactor_nonneg from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtBudgets

set_option autoImplicit false

variable {c : Constants}

/-- The norm price of the grouped occupation-column budget, expressed
using the two reduced fourth moments and the two Wick squares. -/
def registeredReceiptCaughtPrice (A : Shear c) (f : Amp) (d M D₄ E₄ q₀ r₀ : ℝ) : ℝ :=
  let τ := (-1 : ℝ) / c.hbar
  let g := Real.sqrt (8 * (D₄ + E₄))
  gaussianFactor * (d * (M * g + 1) +
    3 * (|τ| * (Real.sqrt q₀ + Real.sqrt r₀) + |τ * (A.form (shift f)).r|))

variable {P : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
  (o : OperatingData completedHilbert) {C : RegisteredCollapseChoices F p o}

local notation "x" => finalCut F p o

/-- Build the joint input graph and the degree-three column budget on the same registered
caught vector, using the literal reached laws and Wick readings. -/
theorem registeredReceiptCaught_columns
    (A : Shear c) (S : Sectors (x).H) (basis : WhiteBasis)
    (hBoundary : (x).θ.boundary = A.boundary S basis)
    {H : Harmonics} {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    {barrier : Barrier} {span : Body.Span barrier} {a b : ℝ} (i l : Bool)
    {L : Body.Catch span R (Body.mark l) a b} (W : Body.Swap x H L)
    (physical : Bool) (prepare : Unitary (x).H (x).H)
    (hDate : C.A.first ≤ R) (v : Letters.E)
    {M N d D₄ E₄ q₀ r₀ : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hTo : PowerTwoBound (x).F.energy
      (MovingDigitTruePrice.spectralChart (registeredFactors F p o)).symm M)
    (hFrom : PowerTwoBound (x).F.energy
      (MovingDigitTruePrice.spectralChart (registeredFactors F p o)) N)
    (fieldLaw equipmentLaw : Measure ℝ)
    (hField : Integrable (fun e : ℝ => (1 + e) ^ (4 : ℕ)) fieldLaw)
    (hEquipment : Integrable (fun e : ℝ => (1 + e) ^ (4 : ℕ)) equipmentLaw)
    (hFieldBound : (∫ e, (1 + e) ^ (4 : ℕ) ∂fieldLaw) ≤ D₄)
    (hEquipmentBound : (∫ e, (1 + e) ^ (4 : ℕ) ∂equipmentLaw) ≤ E₄)
    (hLaw : ReachedReceiptLaws W
      (registeredReceiptCaughtInput F p o i l W physical prepare hDate v) fieldLaw equipmentLaw)
    (hWick : WickSquareReadings W A S basis (compactPositionAmp c H hθ hR)
      (registeredReceiptCaughtInput F p o i l W physical prepare hDate v) q₀ r₀) :
    let E := (ReceiptFreeCharge.ofSwap W).total
    let u := registeredReceiptCaughtInput F p o i l W physical prepare hDate v
    let f := compactPositionAmp c H hθ hR
    ∃ (z : W.kit.H.E) (budget : lp (fun _ : Fin L.count → ℕ => ℝ) 2),
      Graph (E.power 2) u z ∧ ‖z‖ ≤ Real.sqrt (8 * (D₄ + E₄)) ∧
      (∀ n, let ξ := (x).J.symm (occupationCoordinates W u n)
        ∃ z₁ κ, Graph ((S.fock c.hbar).energy.power 1) ξ z₁ ∧
          ShearColumnBound A S basis f ξ κ ∧
          receiptPrecursorPrice 3 (d * (‖z₁‖ + ‖ξ‖) + 3 * κ) ≤ ‖budget n‖) ∧
      ‖budget‖ ≤ registeredReceiptCaughtPrice A f d M D₄ E₄ q₀ r₀ := by
  intro E u f
  have hCarrier := (registered_carrierPowerTwo_iff F p o M N).mpr ⟨hTo, hFrom⟩
  obtain ⟨ρ, σ, hρ, hσ, hρLaw, hσLaw⟩ := hLaw
  obtain ⟨z, hz, hzBound⟩ := input_power_two_of_reduced_fourth W (D := D₄) (P := E₄) hρ hσ
    (by rwa [hρLaw]) (by rwa [hσLaw]) (by rwa [hρLaw]) (by rwa [hσLaw])
  have hzPrice : ‖z‖ ≤ Real.sqrt (8 * (D₄ + E₄)) :=
    (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hzBound)).mpr hzBound
  obtain ⟨y, hy, hyNorm⟩ := ordinary_fibre_power_one W A S basis hBoundary hM hCarrier hz
  obtain ⟨w, hq, hr⟩ := hWick
  obtain ⟨budget, hColumns, hBudget⟩ := aggregate_weyl_budget W A S basis f hd y hy w
  have hyBound := hyNorm.trans (mul_le_mul_of_nonneg_left hzPrice hM)
  have hqNorm : ‖w.quadratic‖ = Real.sqrt q₀ := by rw [← hq, Real.sqrt_sq (norm_nonneg _)]
  have hrNorm : ‖w.linear‖ = Real.sqrt r₀ := by rw [← hr, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨z, budget, hz, hzPrice, ?_, hBudget.trans ?_⟩
  · exact hColumns
  · dsimp only [registeredReceiptCaughtPrice]
    rw [hρ.1, hqNorm, hrNorm, mul_one]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hyBound _) hd) _)
      gaussianFactor_nonneg

variable {k : ℕ → ℕ} (q : CutPlan F.stopLaws P k) (s : OperatingData completedHilbert)
  (D : InstalledChoices C)

set_option maxHeartbeats 1800000 in
/-- One localized signed exchange serves both physical catches, each
prepared by that same exchange on the original marked input. The two
raw laws and Wick readings are specific to each actual caught state. -/
theorem exists_registeredReceiptCaughtBudgetRate {K : Hilbert}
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
        ∀ {barrier : Barrier} {span : Body.Span barrier} {a b : ℝ}
          {L : ∀ l : Bool, Body.Catch span R (Body.mark l) a b} (W : ∀ l, Body.Swap x H (L l))
          (i : Bool) (hDate : C.A.first ≤ R) (v : Letters.E) {M N : ℝ}, 0 ≤ M → 0 ≤ N →
          PowerTwoBound (x).F.energy chart.symm M → PowerTwoBound (x).F.energy chart N →
          let E := fun l => (ReceiptFreeCharge.ofSwap (W l)).total
          let u := fun l => registeredReceiptCaughtInput F p o i l (W l) true U hDate v
          let f := compactPositionAmp c H hθ hR
          ∀ (fieldLaw equipmentLaw : Bool → Measure ℝ) {D₄ E₄ q₀ r₀ : Bool → ℝ},
          (∀ l, Integrable (fun e : ℝ => (1 + e) ^ (4 : ℕ)) (fieldLaw l)) →
          (∀ l, Integrable (fun e : ℝ => (1 + e) ^ (4 : ℕ)) (equipmentLaw l)) →
          (∀ l, (∫ e, (1 + e) ^ (4 : ℕ) ∂fieldLaw l) ≤ D₄ l) →
          (∀ l, (∫ e, (1 + e) ^ (4 : ℕ) ∂equipmentLaw l) ≤ E₄ l) →
          (∀ l, ReachedReceiptLaws (W l) (u l) (fieldLaw l) (equipmentLaw l)) →
          (∀ l, WickSquareReadings (W l) A S basis f (u l) (q₀ l) (r₀ l)) →
          ∀ l,
            let g := Real.sqrt (8 * (D₄ l + E₄ l))
            let price := registeredReceiptCaughtPrice A f (cW / R ^ j) M (D₄ l) (E₄ l) (q₀ l) (r₀ l)
            let u₁ := (W l).kit.split.left.pull (unitaryOp U) (u l)
            let u₂ := (W l).kit.split.left.pull (unitaryOp (datedReceiptPrecursor x H hR)) (u l)
            ‖u₁ - u₂‖ ≤ price ∧ ∃ y₁ y₂,
              Graph ((E l).power 1) u₁ y₁ ∧ Graph ((E l).power 1) u₂ y₂ ∧
              ‖y₁ - y₂‖ ^ 2 ≤ price *
                (2 * (2 + cC * M * N) * R ^ 14 + 2 * (cD * M * N + 1) * R ^ 4) * g := by
  obtain ⟨cW, hW, cD, hD, cC, hC, hRate⟩ :=
    exists_registeredReceiptCommonRate F p q o s D B J ht A S basis hBoundary H hθ j
  refine ⟨cW, hW, cD, hD, cC, hC, ?_⟩
  intro R hR hlarge hmesh hpair hp plane chart
  obtain ⟨U, hSupport, hInv, hSigned, hUncaught, hCaught⟩ := hRate hR hlarge hmesh hpair hp
  refine ⟨U, hSupport, hInv, hSigned, hUncaught, ?_⟩
  intro barrier span a b L W i hDate v M N hM hN hTo hFrom E u f fieldLaw equipmentLaw D₄ E₄ q₀ r₀
    hField hEquipment hFieldBound hEquipmentBound hLaw hWick l g price u₁ u₂
  have hd : 0 ≤ cW / R ^ j := by positivity
  obtain ⟨z, budget, hGraph, hz, hColumns, hBudget⟩ :=
    registeredReceiptCaught_columns F p o A S basis hBoundary hθ hR i l (W l) true U hDate v
      hM hd hTo hFrom (fieldLaw l) (equipmentLaw l) (hField l) (hEquipment l)
      (hFieldBound l) (hEquipmentBound l) (hLaw l) (hWick l)
  obtain ⟨hNorm, y₁, y₂, hy₁, hy₂, hCharge⟩ :=
    hCaught i l (W l) true U hDate v hM hN hTo hFrom z budget hGraph hColumns
  refine ⟨hNorm.trans hBudget, y₁, y₂, hy₁, hy₂, hCharge.trans ?_⟩
  let chargeFactor := 2 * (2 + cC * M * N) * R ^ 14 + 2 * (cD * M * N + 1) * R ^ 4
  have hFactor : 0 ≤ chargeFactor := by
    dsimp only [chargeFactor]
    positivity
  calc
    _ = ‖budget‖ * chargeFactor * ‖z‖ := by dsimp only [chargeFactor]; ring
    _ ≤ price * chargeFactor * g :=
      mul_le_mul (mul_le_mul_of_nonneg_right hBudget hFactor) hz (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans hBudget) hFactor)

end QG.Scalar.Integration
