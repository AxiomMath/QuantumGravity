import QG.Scalar.Fields.Newton.Readings.HighExpansion
import Mathlib.Data.Nat.Pairing

/-! Uniform graph orders for a subpower number of calibration dyads. -/

noncomputable section

open Filter
open scoped BigOperators

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core

/-- A bound on every cofinal selection yields one input graph order
uniformly over the bank, whose cardinality pays for summing the outputs. -/
theorem orbit_calibration_order_sum {I : Set ℝ} {L : ℕ → ℝ} {k : ℕ}
    (hL : Tendsto L atTop atTop) (B : ℕ → Finset ℕ)
    (hCard : subpower atTop L (fun n => ((B n).card : ℝ)) 0)
    (A : ℕ → ℕ → ℝ → EndJ)
    (hA : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ d : ℕ → ℕ,
      (∀ᶠ n in atTop, d n ∈ B (φ n)) → HighOrder c I (L ∘ φ) k (fun n => A (φ n) (d n))) :
    HighOrder c I L k (fun n s => ∑ d ∈ B n, A n d s) := by
  intro m
  let Good (b : ℕ) (ξ : ℝ) (n d : ℕ) : Prop :=
    ∀ s ∈ I, ∀ (G : Spectrum completedHilbert) (R : ℝ),
      ((G = Ec ∧ 1 ≤ R) ∨ (G = Jc ∧ R = 1)) → R ≤ (L n)^(41/100:ℝ) →
      ∀ {D : ℝ}, ∀ v : Core, HighBall G b R D v.val →
        HighBall G m R ((L n)^ξ * ((L n)⁻¹ * Real.sqrt R)^k * D) (A n d s v).val
  have hUniform : ∃ b : ℕ, ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ d ∈ B n, Good b ξ n d := by
    by_contra hFail
    have hBad (b : ℕ) : ∃ ξ > (0:ℝ), ∃ᶠ n in atTop, ∃ d ∈ B n, ¬Good b ξ n d := by
      have hNo : ¬ ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ d ∈ B n, Good b ξ n d :=
        fun h => hFail ⟨b, h⟩
      obtain ⟨ξ, hξ⟩ := not_forall.mp hNo
      obtain ⟨hPos, hξFail⟩ := not_imp.mp hξ
      refine ⟨ξ, hPos, (not_eventually.mp hξFail).mono fun n hn => ?_⟩
      obtain ⟨d, hd⟩ := not_forall.mp hn
      exact ⟨d, (not_imp.mp hd).1, (not_imp.mp hd).2⟩
    choose ξ hξ hBadAt using hBad
    have hPick (a : ℕ) : ∃ n ≥ a, ∃ d ∈ B n, ¬Good (Nat.unpair a).1 (ξ (Nat.unpair a).1) n d :=
      frequently_atTop.mp (hBadAt (Nat.unpair a).1) a
    choose φ hAfter d hIn hBadSelected using hPick
    have hTop : Tendsto φ atTop atTop := tendsto_atTop_mono hAfter tendsto_id
    obtain ⟨b, hb⟩ := hA φ hTop d (Eventually.of_forall hIn) m
    have hLate : ∀ᶠ a in atTop, Good b (ξ b) (φ a) (d a) := hb (ξ b) (hξ b)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hLate
    have hBadPair := hBadSelected (Nat.pair b N)
    rw [Nat.unpair_pair] at hBadPair
    exact hBadPair (hN (Nat.pair b N) (Nat.right_le_pair b N))
  obtain ⟨b, hb⟩ := hUniform
  refine ⟨b, ?_⟩
  intro ξ hξ
  have hHalf := half_pos hξ
  filter_upwards [hb (ξ/2) hHalf, hCard (ξ/2) hHalf, hL.eventually_gt_atTop 0]
    with n hGood hCount hPos
  intro s hs G R hG hR D v hv
  let x := (L n)⁻¹ * Real.sqrt R
  let C := (L n)^(ξ/2) * x^k * D
  have hSum : HighBall G m R (∑ _d ∈ B n, C) (∑ d ∈ B n, (A n d s v).val) :=
    HighBall.sum (B n) fun d hd => hGood d hd s hs G R hG hR v hv
  have hR₀ : 0 ≤ R := zero_le_one.trans (hG.elim (fun h => h.2) (fun h => h.2.ge))
  have hD : 0 ≤ D := (norm_nonneg _).trans hv.norm
  have hC : 0 ≤ C := by dsimp only [C, x]; positivity
  rw [zero_add, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hCount
  have hCost : (∑ _d ∈ B n, C) ≤ (L n)^ξ * x^k * D := calc
    _ = ((B n).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L n)^(ξ/2) * C := mul_le_mul_of_nonneg_right hCount hC
    _ = ((L n)^(ξ/2) * (L n)^(ξ/2)) * x^k * D := by dsimp only [C]; ring
    _ = _ := by rw [← Real.rpow_add hPos, add_halves]
  simpa only [LinearMap.sum_apply, Submodule.coe_sum] using hSum.mono hR₀ hCost

end QG.Scalar.Dynamics.Einstein
