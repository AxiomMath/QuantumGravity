import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOperator
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCosine

/-! The physical cosine series is absolutely summable in operator norm
on a total number square. -/

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The physical coefficient on each cube triple gives a norm-summable
series on the total count square, including the fixed Fock spectators. -/
theorem newton_hit_shell_series {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ u ≤ 1/4, ρ u = 0) (hρ₁ : ∀ u ≥ 1, ρ u = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ v ∈ I, ∃ k ∈ v.region, k ∈ wickVertexPhysicalShell s ℓ)
    (t : WickVertexShellIndex I) (r cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) :
    let d (j : Fin 3) := (t.1 j).val.1
    let i (j : Fin 3) := (t.1 j).val.2
    let l := wickVertexCubeCoefficientLabels d i t.2.1
    ∃ B : (Fin 9 → ℕ) → Op completedHilbert,
      (∀ n x y, newtonHitQ r x = x → newtonHitQ r y = y →
        ⟪x, B n y⟫_ℂ = ∑' m, wickVertexCubeTranslatedForm C (l n) completedSectors c.hbar m cap F x y) ∧
      Summable (fun n => ((Real.sqrt s : ℂ) * wickVertexDyadic_shellCoefficient C c R ρ s ℓ t n) • B n) := by
  intro d i l
  obtain ⟨B,K,hK,hB,hForm⟩ := newton_hit_cosine_operators C d i t.2.1 c.quantum.ne' r cap F hF
  refine ⟨B,fun n x y hx hy => ?_,?_⟩
  · simpa only [hx,hy] using hForm n x y
  let w := wickVertexCubeWidths (fun j => (2 : ℝ)^d j * (1 / (N : ℝ)))
  let G := wickVertexPlateauPhysicalSymbol c (t.2.2 0) (t.2.2 1) (t.2.2 2) R ρ ℓ s d i
    (wickVertexShellFrameMultiplier C i t.2.1 t.2.2)
  let a := wickVertexDyadic_shellCoefficient C c R ρ s ℓ t
  let W (n : Fin 9 → ℕ) := ∏ j, relativeEntry_wickShellCosineWeight (n j)
  obtain ⟨A, hA, hCoeff⟩ := wickVertexDyadic_uniformCoeff C c R hρ hρ₀ hρ₁
  let D := A * ℓ^111 / (Real.sqrt s)^9
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hw (j : Fin 9) : 0 < w j := by unfold w wickVertexCubeWidths; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hWeight (n : Fin 9 → ℕ) : 0 ≤ W n :=
    Finset.prod_nonneg fun j _ => by unfold relativeEntry_wickShellCosineWeight; positivity
  have hCoeffPhysical (n : Fin 9 → ℕ) : ‖a n‖ ≤ D * W n := by
    have h := hCoeff hs hℓ I hI t n
    change ‖relativeEntry_wickShell_normalizedCoeff (fun j => s*w j) G n‖ ≤ A * ℓ^111 * W n at h
    rw [wickVertexShellCoeff_scale hs w hw G n, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h
    unfold D
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h
  have hMajor (n : Fin 9 → ℕ) : ‖((Real.sqrt s : ℂ) * a n) • B n‖ ≤
      (Real.sqrt s * D * K) * W n := by
    rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt s * (D * W n)) * K :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hCoeffPhysical n) (Real.sqrt_nonneg _))
          (hB n) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hD (hWeight n)))
      _ = _ := by ring
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hMajor
    ((relativeEntry_wickShellCosineProduct_summable 9).mul_left (Real.sqrt s * D * K))).of_norm

end QG.Scalar.Laboratory
