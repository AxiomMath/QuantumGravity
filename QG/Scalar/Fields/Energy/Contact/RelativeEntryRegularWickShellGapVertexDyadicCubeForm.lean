import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSectorSum
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPrice

/-! The physical cosine series on one cube triple after summing all sectors. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-- The nine-index cosine series of the upward count-inserted form on a
physical cube triple converges absolutely after summing the full clipped
Fock inputs. Its price is in unit frequencies with the physical `s⁻¹`
scaling. The adjoint is obtained by conjugating the same form in reverse. -/
theorem wickVertexDyadic_cubeForm_allSectors {N : ℕ} (C : WickVertexCubeFamily N)
    {H : Hilbert} (S : Sectors H) {ħ e D s : ℝ}
    (hħ : 0 < ħ) (he : 0 < e) (hD : 0 ≤ D) (hs : 0 < s)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ ħ * ‖k‖)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool)
    (hCube : ∀ j, wickVertexHalfOpenCube ((2 : ℝ)^r j * (1 / (N : ℝ))) (i j).val ⊆ ann)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (G : (Fin 9 → ℝ) → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (hCoeff : ∀ n, ‖relativeEntry_wickShell_normalizedCoeff
      (fun j => s * wickVertexCubeWidths (fun l => (2 : ℝ)^r l * (1 / (N : ℝ))) j) G n‖ ≤
      A * ∏ j, relativeEntry_wickShellCosineWeight (n j)) (u v : H.E) :
    let Q := (S.fock ħ).energy.P (Iic D)
    let w (j : Fin 3) := (2 : ℝ)^r j * (1 / (N : ℝ))
    let M (j : Fin 3) := (Real.sqrt 2 / Real.sqrt (s*w j))^3
    let c := relativeEntry_wickShell_normalizedCoeff (wickVertexCubeWidths w) G
    let l := wickVertexCubeCoefficientLabels r i b
    let J (n : Fin 9 → ℕ) := countMiddleTranslate S ħ
      (relativeEntry_countMiddle (wickVertexCubeColumns C (l n) S) cap (wickVertexCubeSlot (l n) 1) F)
    let Z (n : Fin 9 → ℕ) (m : ℕ) :=
      (∫ t, ⟪countOuterRow S (m+1) (C.amplitude (l n 0)) (Q u) t,
        J n t (countOuterRow S m (C.amplitude (l n 2)) (Q v) t)⟫_ℂ) / ((2 * Real.pi)^3 : ℝ)
    let row (n : Fin 9 → ℕ) := (Real.sqrt s : ℂ) * c n * (∑' m, Z n m)
    (∀ n, Summable (fun m => ‖Z n m‖)) ∧ Summable (fun n => ‖row n‖) ∧
      ‖∑' n, row n‖ ≤ (s⁻¹ * A * (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) *
        M 0 * M 2 * (D/e)) * ‖Q u‖ * ‖Q v‖) *
        (∑' n : Fin 9 → ℕ, ∏ j, relativeEntry_wickShellCosineWeight (n j)) := by
  intro Q w M c l J Z row
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hw (j : Fin 3) : 0 < w j := by unfold w; positivity
  let L (j : Fin 3) := (Real.sqrt 2 / Real.sqrt (w j))^3
  have hL (j : Fin 3) : L j = (Real.sqrt s)^3 * M j := by
    unfold M L
    rw [Real.sqrt_mul hs.le]
    field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr (hw j)).ne']
  have hL₀ (j : Fin 3) : 0 ≤ L j := by unfold L; positivity
  have hSup (n : Fin 9 → ℕ) (j : Fin 3) : ∀ a, ∀ᵐ k ∂volume, ‖C.mode (l n j) k a‖ ≤ L j :=
    fun a => ae_of_all _ fun k => wickVertexDyadic_modeSup C (l n j) k a
  have hSupp (n : Fin 9 → ℕ) (j : Fin 3) (k : Space3) (hk : k ∉ ann) (a : Component) :
      C.mode (l n j) k a = 0 := by
    rw [wickVertexCubeMode_zero_off C (l n j) (fun h => hk (hCube j h)), Pi.zero_apply]
  have hForm (n : Fin 9 → ℕ) : Summable (fun m => ‖Z n m‖) ∧
      ‖∑' m, Z n m‖ ≤ (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) *
        L 0 * L 2 * (D/e)) * ‖Q u‖ * ‖Q v‖ := by
    simpa only [abs_of_nonneg (hL₀ 0), abs_of_nonneg (hL₀ 2)] using
      wickVertexDyadic_energyForm_allSectors S hħ he hD ha hAnn (wickVertexCubeColumns C (l n) S)
        cap (wickVertexCubeSlot (l n) 1) F hF (C.amplitude (l n 0)) (C.amplitude (l n 2))
        (hSup n 0) (hSup n 2) (hSupp n 0) (hSupp n 2) u v
  let W (n : Fin 9 → ℕ) := ∏ j, relativeEntry_wickShellCosineWeight (n j)
  have hC (n : Fin 9 → ℕ) : ‖c n‖ ≤ (A / (Real.sqrt s)^9) * W n := by
    have h := hCoeff n
    rw [wickVertexShellCoeff_scale hs (wickVertexCubeWidths w) (fun _ => hw _) G n,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h
  let K := s⁻¹ * A * (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) *
    M 0 * M 2 * (D/e)) * ‖Q u‖ * ‖Q v‖
  have hRow (n : Fin 9 → ℕ) : ‖row n‖ ≤ K * W n := by
    dsimp only [row]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt s * ((A / (Real.sqrt s)^9) * W n)) *
          ((Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) *
            L 0 * L 2 * (D/e)) * ‖Q u‖ * ‖Q v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hC n) (Real.sqrt_nonneg _)) (hForm n).2
          (norm_nonneg _) (by
            unfold W
            exact mul_nonneg (div_nonneg hA (by positivity))
              (Finset.prod_nonneg fun j _ => by unfold relativeEntry_wickShellCosineWeight; positivity)
              |> mul_nonneg (Real.sqrt_nonneg _))
      _ = _ := by
        rw [hL 0, hL 2]
        unfold K
        rw [show s⁻¹ = ((Real.sqrt s)^2)⁻¹ by rw [Real.sq_sqrt hs.le]]
        field_simp [(Real.sqrt_pos.mpr hs).ne', he.ne']
  have hW := relativeEntry_wickShellCosineProduct_summable 9
  have hSummable : Summable (fun n => ‖row n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hRow (hW.mul_left K)
  refine ⟨fun n => (hForm n).1, hSummable, (norm_tsum_le_tsum_norm hSummable).trans ?_⟩
  rw [← tsum_mul_left]
  exact hSummable.tsum_le_tsum hRow (hW.mul_left K)

end QG.Scalar.Fields
