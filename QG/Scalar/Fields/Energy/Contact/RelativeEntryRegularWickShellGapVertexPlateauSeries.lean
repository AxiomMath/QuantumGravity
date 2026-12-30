import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauPhysical

/-! The checked translated cube series is fixed by the two literal averages. -/

noncomputable section

open MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private wickVertexPlateauPhysicalSymbol_continuous
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauPhysical

/-- The physical series from the distinct-mode occupation columns, in the
unit-profile range, converges to the exact signed plane operator. The
prescribed Fourier averages fix this limit. -/
theorem wickVertexPlateauPhysicalSeries_fixed {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (a₀ a₁ a₂ : Component) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {ℓ s : ℝ} (hℓ : 1 ≤ ℓ) (hs : 0 < s) (d : Fin 3 → ℤ)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (P : (Fin 9 → ℝ) → ℝ) (hP : Continuous P)
    {H : Hilbert} (S : Sectors H) (m cap : ℕ) (hm : m ≤ cap)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂)
    {A : ℝ} (hA : 0 ≤ A)
    (hCoeff : ∀ n, ‖relativeEntry_wickShell_normalizedCoeff
      (wickVertexCubeWidths fun j => (2 : ℝ) ^ d j * (1 / (N : ℝ)))
      (wickVertexPlateauPhysicalSymbol c a₀ a₁ a₂ R ρ ℓ s d i P) n‖ ≤
        A * ∏ j, relativeEntry_wickShellCosineWeight (n j)) :
    let l := wickVertexCubeCoefficientLabels d i b
    let G := wickVertexPlateauPhysicalSymbol c a₀ a₁ a₂ R ρ ℓ s d i P
    let coeff := relativeEntry_wickShell_normalizedCoeff
      (wickVertexCubeWidths fun j => (2 : ℝ) ^ d j * (1 / (N : ℝ))) G
    let avg (B : Op H) := relativeEntry_countOrderedAverages (S.fock c.hbar).energy
      ((relativeEntry_countSquareEnergy c.hbar).spectral S) (C₁/s) (C₂/s^2) B
      wickVertexPlateauWindow_integrable
    ∃ B : (Fin 9 → ℕ) → Op H, ∃ U : Op H,
      (∀ n, RelativeEntryWickShellRealizes S m (C.mode (l n 0)) (C.mode (l n 1))
        (C.mode (l n 2)) (B n)) ∧
      (∀ u v, ⟪u, U v⟫_ℂ = ∫ p, wickVertexCubeSymbolKernel C d i b G
        (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m) ∧
      let row (n : Fin 9 → ℕ) := (((s⁻¹ : ℝ) : ℂ) * coeff n) • B n +
        ((((s⁻¹ : ℝ) : ℂ) * coeff n) • B n).adjoint
      let T := ((s⁻¹ : ℝ) : ℂ) • U + (((s⁻¹ : ℝ) : ℂ) • U).adjoint
      HasSum row T ∧ HasSum (fun n => avg (row n)) T ∧ avg T = T := by
  intro l G coeff avg
  have hG := wickVertexPlateauPhysicalSymbol_continuous c a₀ a₁ a₂ R hρ hρ₀ hρ₁ hℓ s d i P hP
  obtain ⟨Mf, Mg, _, _, _, _, B, hB, hContact, hAvg, _⟩ :=
    wickVertexCubeOrdered C d i b S c.quantum.ne' m cap (fun _ => 1) (fun _ => by norm_num)
      (C₁/s) (C₂/s^2) wickVertexPlateauWindow_integrable s⁻¹ G hA hCoeff
  have hMode (n : Fin 9 → ℕ) : RelativeEntryWickShellRealizes S m
      (C.mode (l n 0)) (C.mode (l n 1)) (C.mode (l n 2)) (B n) := by
    intro u v
    rw [hContact n u v]
    exact wickVertexCubeUncutPlane C (l n) S c.quantum.ne' m cap hm u v
  let K := relativeEntry_wickShellSeriesCost m cap Mf Mg
  have hMajor (n : Fin 9 → ℕ) : ‖coeff n • B n‖ ≤
      (K * A) * ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
    rw [norm_smul, mul_comm ‖coeff n‖]
    refine (mul_le_mul (hB n) (hCoeff n) (norm_nonneg _) (?_ : 0 ≤ K)).trans_eq ?_
    · exact relativeEntry_wickShellSeriesCost_nonneg m cap Mf Mg
    · rw [mul_assoc]
  have hUp : Summable (fun n => coeff n • B n) :=
    Summable.of_norm_bounded ((relativeEntry_wickShellCosineProduct_summable 9).mul_left (K * A)) hMajor
  let U := ∑' n, coeff n • B n
  have hU (u v : H.E) : ⟪u, U v⟫_ℂ = ∫ p, wickVertexCubeSymbolKernel C d i b G
      (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m := by
    let ev := (innerSL ℂ u).comp ((ContinuousLinearMap.apply ℂ H.E) v)
    apply (hUp.hasSum.mapL ev).unique
    apply (wickVertexCubeKernel_hasSum C d i b S m u v G hG hCoeff).congr_fun
    intro n
    change ⟪u, (coeff n • B n) v⟫_ℂ = ∫ p,
      coeff n * relativeEntry_wickShellKernel (C.mode (l n 0)) (C.mode (l n 1)) (C.mode (l n 2))
        (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m
    rw [smul_apply, inner_smul_right, hMode n u v, integral_const_mul]
  refine ⟨B, U, hMode, hU, ?_⟩
  have hFix := (wickVertexPlateauPhysicalAverages_fixed C c a₀ a₁ a₂ R hρ hρ₀ hρ₁ hℓ hs d i b P hP
    S m U hC₁ hC₂ hU).2.2 ((s⁻¹ : ℝ) : ℂ)
  have hScaled := hUp.hasSum.const_smul ((s⁻¹ : ℝ) : ℂ)
  have hAdj := hScaled.mapL (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H.E) (F := H.E)).toLinearIsometry.toContinuousLinearMap
  have hRow := hScaled.add hAdj
  simp only [smul_smul] at hRow
  refine ⟨hRow, ?_, hFix⟩
  let row (n : Fin 9 → ℕ) := (((s⁻¹ : ℝ) : ℂ) * coeff n) • B n +
    ((((s⁻¹ : ℝ) : ℂ) * coeff n) • B n).adjoint
  let T := ((s⁻¹ : ℝ) : ℂ) • U + (((s⁻¹ : ℝ) : ℂ) • U).adjoint
  have hEq : (∑' n, row n) = T := hRow.tsum_eq
  change avg T = T at hFix
  change HasSum (fun n => avg (row n)) (avg (∑' n, row n)) at hAvg
  rw [hEq, hFix] at hAvg
  exact hAvg

end QG.Scalar.Fields
