import QG.Scalar.Fields.Newton.Readings.HighExpansion
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSandwich
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! First-variation lines for high sandwiches and polynomial tests. -/

noncomputable section

open Filter Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private pairAmp_im_real_smul from QG.Scalar.Fields.Newton.Readings.NewtonJetLine
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private outgoing_subpower_of_comp from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem high_chain_subpower_abs {L C : ℕ → ℝ} (h : subpower atTop L C 0) :
    subpower atTop L (fun n => |C n|) 0 := by
  simpa only [subpower, abs_abs] using h

private theorem jet_line_polynomial {H : Hilbert} {S : Sectors H} {J : Spectrum H}
    {f g : Amp} {t : Amp → ℝ} {B : Module.End ℂ (movingEnergyCore J)} {C : ℝ}
    (h : NewtonJetLine S f t g B C) (p : ℝ[X]) :
    let a := deriv p.eval (t f)
    NewtonJetLine S f (fun y => p.eval (t y)) (a • g) ((a : ℂ) • B) (|a| * C) := by
  intro a
  have hScaled := h.smul a
  refine ⟨hScaled.valid, hScaled.weighted, hScaled.price, hScaled.stone, ?_⟩
  intro v hv hvW
  have hp : HasDerivAt p.eval a (t (f + (0 : ℝ) • v)) := by
    rw [zero_smul, add_zero]
    exact p.differentiableAt.hasDerivAt
  rw [pairAmp_im_real_smul, show -2 * (a * (pairAmp g v).im) =
    a * (-2 * (pairAmp g v).im) by ring]
  exact hp.comp 0 (h.deriv v hv hvW)

variable {c : Constants} {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
  {T S : ℕ → Op completedHilbert} {t u : ℕ → Amp → ℝ}

local notation "EndJ" => Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))

/-- The first variation of the sandwich uses one direction at each date
for all label orders, with the literal coefficient of the ordered sandwich. -/
theorem high_sandwich_line {B Q W D : ℕ → ℝ → EndJ} (hL : Tendsto L atTop atTop)
    (h : HighExpansion c I L y T t B Q) (h' : HighExpansion c I L y S u W D) :
    ∃ C : ℕ → ℕ → ℝ, (∀ k, subpower atTop (Real.log ∘ L) (fun n => C n k) 0) ∧
      ∀ᶠ n in atTop, ∀ s ∈ I, ∃ g : Amp,
        NewtonJetLine completedSectors (toAmp c (y n s)) (fun f => (t n f)^2 * u n f) g
          (newtonCubicFirst (t n (toAmp c (y n s))) (u n (toAmp c (y n s))) (B n s) (W n s))
          (C n 321) ∧
        ∀ k, normAmp (weightAmp (labelWeight k) g) ≤ C n k := by
  obtain ⟨A, hA, hValA⟩ := h.scalar
  obtain ⟨U, hU, hValU⟩ := h'.scalar
  obtain ⟨CB, hCB, hLineB⟩ := h.line
  obtain ⟨CW, hCW, hLineW⟩ := h'.line
  let M (n k : ℕ) := |A n| * |A n| * |CW n k|
  let N (n k : ℕ) := 2 * |A n| * |U n| * |CB n k|
  refine ⟨fun n k => |M n k| + |N n k|, ?_, ?_⟩
  · intro k
    have hLog : Tendsto (Real.log ∘ L) atTop atTop := Real.tendsto_log_atTop.comp hL
    have hTwo : subpower atTop (Real.log ∘ L) (fun _ => 2) 0 :=
      outgoing_subpower_of_comp hLog (radialSubpower_const 2)
    have hAbsA := high_chain_subpower_abs hA
    have hAbsU := high_chain_subpower_abs hU
    have hM : subpower atTop (Real.log ∘ L) (fun n => M n k) 0 :=
      closing_pair_subpower_mul hLog (closing_pair_subpower_mul hLog hAbsA hAbsA)
        (high_chain_subpower_abs (hCW k))
    have hN : subpower atTop (Real.log ∘ L) (fun n => N n k) 0 :=
      closing_pair_subpower_mul hLog
        (closing_pair_subpower_mul hLog (closing_pair_subpower_mul hLog hTwo hAbsA) hAbsU)
        (high_chain_subpower_abs (hCB k))
    exact subpower_zero_add hLog hM hN
  · filter_upwards [hValA, hValU, hLineB, hLineW] with n hAtA hAtU hB hW
    intro s hs
    obtain ⟨gB, hJetB, hSizeB⟩ := hB s hs
    obtain ⟨gW, hJetW, hSizeW⟩ := hW s hs
    let f := toAmp c (y n s)
    let φ := t n f
    let α := u n f
    let g := (φ^2) • gW + (2*φ*α) • gB
    have hφ : |φ| ≤ |A n| := (hAtA s hs).trans (le_abs_self _)
    have hα : |α| ≤ |U n| := (hAtU s hs).trans (le_abs_self _)
    have hCoeff : α * (φ + φ) = 2 * φ * α := by ring
    have hDir : (φ*φ) • gW + α • (φ • gB + φ • gB) = g := by
      dsimp only [g]
      rw [← add_smul, smul_smul, hCoeff, pow_two]
    have hOp : ((φ*φ : ℝ) : ℂ) • W n s +
        (α : ℂ) • ((φ : ℂ) • B n s + (φ : ℂ) • B n s) =
        newtonCubicFirst φ α (B n s) (W n s) := by
      rw [newtonCubicFirst, ← add_smul, smul_smul, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, hCoeff, pow_two]
      exact add_comm _ _
    have hScalar : (t n * t n) * u n = fun f => (t n f)^2 * u n f := by
      funext f
      simp only [Pi.mul_apply, pow_two]
    have hProduct := (hJetB.mul hJetB).mul hJetW
    change NewtonJetLine completedSectors f ((t n * t n) * u n)
      ((φ*φ) • gW + α • (φ • gB + φ • gB))
      (((φ*φ : ℝ) : ℂ) • W n s + (α : ℂ) • ((φ : ℂ) • B n s + (φ : ℂ) • B n s)) _ at hProduct
    rw [hScalar, hDir, hOp] at hProduct
    have hSize (k : ℕ) : normAmp (weightAmp (labelWeight k) g) ≤ |M n k| + |N n k| := by
      have hWeightedW := hJetW.weighted k
      have hWeightedB := hJetB.weighted k
      dsimp only [g]
      rw [weighted_amp_add, weightAmp_real_smul, weightAmp_real_smul]
      refine (normAmp_add_bound (line_valid hWeightedW _) (line_valid hWeightedB _)).trans ?_
      rw [normAmp_real_smul _ hWeightedW, normAmp_real_smul _ hWeightedB]
      calc
        _ ≤ M n k + N n k := by
          dsimp only [M, N]
          rw [abs_pow, pow_two, abs_mul (2*φ) α, abs_mul (2 : ℝ) φ,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact add_le_add
            (mul_le_mul (mul_le_mul hφ hφ (abs_nonneg _) (abs_nonneg _))
              ((hSizeW k).trans (le_abs_self _)) (Real.sqrt_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hφ (by norm_num)) hα
              (abs_nonneg _) (by positivity)) ((hSizeB k).trans (le_abs_self _))
              (Real.sqrt_nonneg _) (by positivity))
        _ ≤ _ := add_le_add (le_abs_self _) (le_abs_self _)
    exact ⟨g, ⟨hProduct.valid, hProduct.weighted, hSize 321, hProduct.stone, hProduct.deriv⟩, hSize⟩

/-- Polynomial evaluation scales the line by the ordinary scalar derivative,
using the same direction at every weighted order before rescaling. -/
theorem high_polynomial_line {B Q : ℕ → ℝ → EndJ} (hL : Tendsto L atTop atTop)
    (h : HighExpansion c I L y T t B Q) (p : ℕ → ℝ[X])
    (hDerivative : ∃ C : ℕ → ℝ, subpower atTop (Real.log ∘ L) C 0 ∧
      ∀ᶠ n in atTop, ∀ s ∈ I, |deriv (p n).eval (t n (toAmp c (y n s)))| ≤ C n) :
    ∃ C : ℕ → ℕ → ℝ, (∀ k, subpower atTop (Real.log ∘ L) (fun n => C n k) 0) ∧
      ∀ᶠ n in atTop, ∀ s ∈ I, ∃ g : Amp,
        NewtonJetLine completedSectors (toAmp c (y n s)) (fun f => (p n).eval (t n f)) g
          (((deriv (p n).eval (t n (toAmp c (y n s))) : ℝ) : ℂ) • B n s) (C n 321) ∧
        ∀ k, normAmp (weightAmp (labelWeight k) g) ≤ C n k := by
  obtain ⟨A, hA, hBound⟩ := hDerivative
  obtain ⟨CB, hCB, hLine⟩ := h.line
  have hLog : Tendsto (Real.log ∘ L) atTop atTop := Real.tendsto_log_atTop.comp hL
  refine ⟨fun n k => |A n| * |CB n k|, fun k =>
    closing_pair_subpower_mul hLog (high_chain_subpower_abs hA) (high_chain_subpower_abs (hCB k)), ?_⟩
  filter_upwards [hBound, hLine] with n hPrice hB
  intro s hs
  obtain ⟨g, hJet, hNorm⟩ := hB s hs
  let a := deriv (p n).eval (t n (toAmp c (y n s)))
  have hAbs : |a| ≤ |A n| := (hPrice s hs).trans (le_abs_self _)
  have hNorm' (k : ℕ) : normAmp (weightAmp (labelWeight k) (a • g)) ≤ |A n| * |CB n k| := by
    rw [weightAmp_real_smul, normAmp_real_smul a (hJet.weighted k)]
    exact mul_le_mul hAbs ((hNorm k).trans (le_abs_self _)) (Real.sqrt_nonneg _) (abs_nonneg _)
  have hJet' := jet_line_polynomial hJet (p n)
  exact ⟨a • g, ⟨hJet'.valid, hJet'.weighted, hNorm' 321, hJet'.stone, hJet'.deriv⟩, hNorm'⟩

end QG.Scalar.Fields
