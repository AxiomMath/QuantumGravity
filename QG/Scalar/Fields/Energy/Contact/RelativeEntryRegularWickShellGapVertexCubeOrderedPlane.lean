import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeSeriesPlane

/-! Agreement of the signed ordered cube series with its original uncut plane contact. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-- Below the cap, the signed operator before averaging has the exact
spin-summed plane matrix elements. Its two prescribed spectral averages
are the norm sum of the corresponding averaged translated rows. -/
theorem wickVertexCubeOrderedPlane {N : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) (m cap : ℕ) (hm : m ≤ cap)
    (wE wSq : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (σ : ℝ) (G : (Fin 9 → ℝ) → ℂ) (hG : Continuous G) {A : ℝ} (hA : 0 ≤ A)
    (hCoeff : ∀ n, ‖relativeEntry_wickShell_normalizedCoeff
      (wickVertexCubeWidths fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))) G n‖ ≤
        A * ∏ j, relativeEntry_wickShellCosineWeight (n j)) :
    let l := wickVertexCubeCoefficientLabels r i b
    let w := fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))
    let c := relativeEntry_wickShell_normalizedCoeff (wickVertexCubeWidths w) G
    let J (u v : H.E) := ∫ p,
      G (wickVertexCubeUnitCoordinates w (fun j => (i j).val) (wickVertexContactMomenta p)) *
        wickVertexCubeKernelWeight C r i b (S.wave (2+m) u) (S.wave (1+m) v) p
        ∂relativeEntry_wickShellMeasure m
    ∃ B : (Fin 9 → ℕ) → Op H,
      (∀ n (u v : H.E), ⟪u, B n v⟫_ℂ =
        (∫ x, ⟪relativeEntry_countAnnihilation S (m+1)
            (relativeEntry_countProbe_memLp (C.amplitude (l n 0)) x) u,
          countMiddleTranslate S hbar
            (relativeEntry_countMiddle (wickVertexCubeColumns C (l n) S) cap
              (wickVertexCubeSlot (l n) 1) (fun _ => 1)) x
            (relativeEntry_countAnnihilation S m
              (relativeEntry_countProbe_memLp (C.amplitude (l n 2)) x) v)⟫_ℂ) /
                ((2 * Real.pi)^3 : ℝ)) ∧
      let row (n : Fin 9 → ℕ) := (((σ : ℂ) * c n) • B n) + (((σ : ℂ) * c n) • B n).adjoint
      let T := ∑' n, row n
      let avg (K : Op H) := relativeEntry_countOrderedAverages (S.fock hbar).energy
        ((relativeEntry_countSquareEnergy hbar).spectral S) wE wSq K hψ
      HasSum row T ∧ HasSum (fun n => avg (row n)) (avg T) ∧
        ∀ u v, ⟪u, T v⟫_ℂ = (σ : ℂ) * J u v + conj ((σ : ℂ) * J v u) := by
  intro l w c J
  obtain ⟨Mf, Mg, _, _, _, _, B, hB, hContact, _, _⟩ :=
    wickVertexCubeOrdered C r i b S hh m cap (fun _ => 1) (fun _ => by norm_num)
      wE wSq hψ σ G hA hCoeff
  refine ⟨B, hContact, ?_⟩
  let P := relativeEntry_wickShellSeriesCost m cap Mf Mg
  have hP : 0 ≤ P := relativeEntry_wickShellSeriesCost_nonneg _ _ _ _
  let z (n : Fin 9 → ℕ) : ℂ := (σ : ℂ) * c n
  let d (n : Fin 9 → ℕ) := ∏ j, relativeEntry_wickShellCosineWeight (n j)
  have hMajor (n : Fin 9 → ℕ) : ‖z n‖ * P ≤ (|σ| * A * P) * d n := by
    calc
      _ = |σ| * ‖c n‖ * P := by
        change ‖(σ : ℂ) * c n‖ * P = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |σ| * (A * d n) * P := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCoeff n) (abs_nonneg σ)) hP
      _ = _ := by ring
  have hSum : Summable (fun n => ‖z n‖ * P) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg (z n)) hP) hMajor
      ((relativeEntry_wickShellCosineProduct_summable 9).mul_left (|σ| * A * P))
  obtain ⟨hRow, hAvg⟩ := relativeEntry_wickShellSeries_ordered (S.fock hbar).energy
    ((relativeEntry_countSquareEnergy hbar).spectral S) wE wSq hψ B z (fun _ => P) hB hSum
  refine ⟨hRow, hAvg, fun u v => ?_⟩
  have hUp (u v : H.E) : HasSum (fun n => z n * ⟪u, B n v⟫_ℂ) ((σ : ℂ) * J u v) := by
    apply ((wickVertexCubeKernel_hasSum C r i b S m u v G hG hCoeff).mul_left (σ : ℂ)).congr_fun
    intro n
    rw [hContact n u v, wickVertexCubeUncutPlane C (l n) S hh m cap hm, integral_const_mul]
    unfold z
    rw [mul_assoc]
  have hDown := (hUp v u).mapL Complex.conjCLE.toContinuousLinearMap
  let M := (innerSL ℂ u).comp ((ContinuousLinearMap.apply ℂ H.E) v)
  apply (hRow.mapL M).unique
  apply ((hUp u v).add hDown).congr_fun
  intro n
  change ⟪u, (z n • B n + (z n • B n).adjoint) v⟫_ℂ =
    z n * ⟪u, B n v⟫_ℂ + conj (z n * ⟪v, B n u⟫_ℂ)
  simp only [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right, smul_apply]
  rw [← inner_conj_symm (z n • B n u) v, inner_smul_right, inner_smul_right]

end QG.Scalar.Fields
