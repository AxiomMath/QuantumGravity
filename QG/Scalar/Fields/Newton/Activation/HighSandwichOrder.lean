import QG.Scalar.Fields.Newton.Activation.HighOrderAlgebra
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSandwich

/-! Fixed orders in the ordered sandwich of two displaced expansions. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "EndJ" => Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))

variable {I : Set ℝ} {L : ℕ → ℝ}

private theorem high_order_product {P U P₀ P₁ P₂ U₀ U₁ U₂ : ℕ → ℝ → EndJ}
    (hL : Tendsto L atTop atTop)
    (hP₀ : HighOrder c I L 0 P₀) (hP₁ : HighOrder c I L 1 P₁) (hP₂ : HighOrder c I L 2 P₂)
    (hU₀ : HighOrder c I L 0 U₀) (hU₁ : HighOrder c I L 1 U₁) (hU₂ : HighOrder c I L 2 U₂)
    (hP : HighOrder c I L 3 (fun n s => P n s - (P₀ n s + P₁ n s + P₂ n s)))
    (hU : HighOrder c I L 3 (fun n s => U n s - (U₀ n s + U₁ n s + U₂ n s))) :
    let C₀ (n : ℕ) (s : ℝ) := P₀ n s * U₀ n s
    let C₁ (n : ℕ) (s : ℝ) := P₀ n s * U₁ n s + P₁ n s * U₀ n s
    let C₂ (n : ℕ) (s : ℝ) := P₀ n s * U₂ n s + P₁ n s * U₁ n s + P₂ n s * U₀ n s
    HighOrder c I L 0 C₀ ∧ HighOrder c I L 1 C₁ ∧ HighOrder c I L 2 C₂ ∧
      HighOrder c I L 3 (fun n s => P n s * U n s - (C₀ n s + C₁ n s + C₂ n s)) := by
  have hPsum := (hP₀.add (hP₁.lower (Nat.zero_le _) hL) hL).add
    (hP₂.lower (Nat.zero_le _) hL) hL
  have hUsum := (hU₀.add (hU₁.lower (Nat.zero_le _) hL) hL).add
    (hU₂.lower (Nat.zero_le _) hL) hL
  have hUall : HighOrder c I L 0 U :=
    ((hU.lower (Nat.zero_le _) hL).add hUsum hL).congr
      (.of_forall fun _ _ _ => sub_add_cancel _ _)
  refine ⟨hP₀.mul hU₀ hL, (hP₀.mul hU₁ hL).add (hP₁.mul hU₀ hL) hL,
    ((hP₀.mul hU₂ hL).add (hP₁.mul hU₁ hL) hL).add (hP₂.mul hU₀ hL) hL, ?_⟩
  have hR := (((hP.mul hUall hL).add (hPsum.mul hU hL) hL).add
    ((hP₁.mul hU₂ hL).add (hP₂.mul hU₁ hL) hL) hL).add
    ((hP₂.mul hU₂ hL).lower (by decide : 3 ≤ 2+2) hL) hL
  exact hR.congr (.of_forall fun n s _ => by
    simp only [sub_mul, mul_sub, add_mul, mul_add]
    abel)

private theorem high_sandwich_coefficients (e : ℂ) (φ α : ℝ) (B D W Q : EndJ) :
    let F : EndJ := (φ : ℂ) • 1
    let G : EndJ := (α : ℂ) • 1
    (F*G)*F = ((φ^2*α : ℝ) : ℂ) • 1 ∧
    (F*G)*(e • B) + (F*(e • W) + (e • B)*G)*F = e • newtonCubicFirst φ α B W ∧
    (F*G)*(e^2 • D) + (F*(e • W) + (e • B)*G)*(e • B) +
        (F*(e^2 • Q) + (e • B)*(e • W) + (e^2 • D)*G)*F =
      e^2 • newtonCubicSecond φ α B D W Q := by
  intro F G
  refine ⟨?_, ?_, ?_⟩
  · simp only [F, G, mul_smul_comm, mul_one, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    module
  · simp only [F, G, newtonCubicFirst, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    module
  · simp only [F, G, newtonCubicSecond, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    module

/-- The retained coefficients of the normalized sandwich have orders
one and two. The difference after retaining both has order three. -/
theorem high_sandwich_order (hL : Tendsto L atTop atTop)
    {φ α : ℕ → ℝ → ℝ} {P U B D W Q : ℕ → ℝ → EndJ}
    (hφ : ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, |φ n s| ≤ (L n)^ξ)
    (hα : ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, |α n s| ≤ (L n)^ξ) :
    let e (n : ℕ) : ℂ := ((L n)⁻¹ : ℝ)
    let F (n : ℕ) (s : ℝ) : EndJ := (φ n s : ℂ) • 1
    let G (n : ℕ) (s : ℝ) : EndJ := (α n s : ℂ) • 1
    HighOrder c I L 1 (fun n s => e n • B n s) →
    HighOrder c I L 2 (fun n s => (e n)^2 • D n s) →
    HighOrder c I L 1 (fun n s => e n • W n s) →
    HighOrder c I L 2 (fun n s => (e n)^2 • Q n s) →
    HighOrder c I L 3 (fun n s => P n s - (F n s + e n • B n s + (e n)^2 • D n s)) →
    HighOrder c I L 3 (fun n s => U n s - (G n s + e n • W n s + (e n)^2 • Q n s)) →
    let C₁ (n : ℕ) (s : ℝ) := e n • newtonCubicFirst (φ n s) (α n s) (B n s) (W n s)
    let C₂ (n : ℕ) (s : ℝ) :=
      (e n)^2 • newtonCubicSecond (φ n s) (α n s) (B n s) (D n s) (W n s) (Q n s)
    HighOrder c I L 1 C₁ ∧ HighOrder c I L 2 C₂ ∧
      HighOrder c I L 3 (fun n s => P n s * U n s * P n s -
        ((((φ n s)^2 * α n s : ℝ) : ℂ) • 1 + C₁ n s + C₂ n s)) := by
  intro e F G hB hD hW hQ hP hU C₁ C₂
  have hF : HighOrder c I L 0 F := (HighOrder.one hL).smul hφ hL
  have hG : HighOrder c I L 0 G := (HighOrder.one hL).smul hα hL
  obtain ⟨hPU₀, hPU₁, hPU₂, hPU⟩ := high_order_product hL hF hB hD hG hW hQ hP hU
  obtain ⟨_, hPUP₁, hPUP₂, hPUP⟩ := high_order_product hL hPU₀ hPU₁ hPU₂ hF hB hD hPU hP
  have hCoeff (n : ℕ) (s : ℝ) :=
    high_sandwich_coefficients (e n) (φ n s) (α n s) (B n s) (D n s) (W n s) (Q n s)
  refine ⟨hPUP₁.congr (.of_forall fun n s _ => (hCoeff n s).2.1),
    hPUP₂.congr (.of_forall fun n s _ => (hCoeff n s).2.2), ?_⟩
  refine hPUP.congr (.of_forall fun n s _ => ?_)
  obtain ⟨h₀, h₁, h₂⟩ := hCoeff n s
  exact congrArg (fun X : EndJ => P n s * U n s * P n s - X)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₀ h₁) h₂)

end QG.Scalar.Fields
