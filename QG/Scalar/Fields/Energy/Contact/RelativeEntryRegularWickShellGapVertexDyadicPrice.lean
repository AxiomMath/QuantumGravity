import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellPlane

/-! The normalized physical outer modes have the original scale-independent unit price. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

open private wickVertexCubeMode_core from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeMode

private theorem wickVertexDyadic_patchEntry_le (P : WickVertexFramePatch) {k : Space3}
    (hk : k ∈ Metric.closedBall P.center P.bump.rIn) (b : Option Bool) (a : Component) :
    ‖wickVertexCubePatchFibre P b k a‖ ≤ 1 := by
  let f := wickVertexCubePatchFibre P b k
  have hPair := wickVertexCubePatchFibre_pair P hk b b
  have hSqSum : (∑ z : Component, ‖f z‖^2) = 1 := by
    have hRe := congrArg Complex.re hPair
    simp only [ite_true, Complex.re_sum, Complex.one_re] at hRe
    change (∑ z : Component, (star (f z) * f z).re) = 1 at hRe
    simpa only [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] using hRe
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
  rw [one_pow, ← hSqSum]
  exact Finset.single_le_sum (fun z _ => sq_nonneg ‖f z‖) (Finset.mem_univ a)

/-- The mode supremum is exactly the product of the three cosine envelope
prices. The frame entry contributes at most one on the closed core. -/
theorem wickVertexDyadic_modeSup {N : ℕ} (C : WickVertexCubeFamily N)
    (l : WickVertexCubeLabel N) (k : Space3) (a : Component) :
    ‖C.mode l k a‖ ≤ (Real.sqrt 2 / Real.sqrt ((2 : ℝ)^l.ring * (1 / (N : ℝ))))^3 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  let s := (2 : ℝ)^l.ring
  let t := 1 / (N : ℝ)
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  by_cases hk : k ∈ wickVertexHalfOpenCube (s*t) l.cell.val
  · have h := wickVertexCubeMode_core hs hk
    have hf := wickVertexDyadic_patchEntry_le (C.patch l.cell)
      (Metric.ball_subset_closedBall (C.core l.cell h)) l.spin a
    change ‖wickVertexCubeMode (C.patch l.cell) s t l.cell.val l.spin l.cosine k a‖ ≤
      (Real.sqrt 2 / Real.sqrt (s*t))^3
    rw [wickVertexCubeMode, indicator_of_mem hk, Pi.smul_apply, smul_eq_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hf).trans ?_
    simpa [div_pow] using relativeEntry_wickShell_normalizedMode_sup (fun _ : Axis => s*t)
      (fun _ => mul_pos hs ht) l.cosine (fun a => k a / (s*t) - l.cell.val a)
  · rw [wickVertexCubeMode_zero_off C l hk, Pi.zero_apply, norm_zero]
    positivity

/-- Each scaled cube has the native `s⁻¹ * √(cap+1)` price. Its physical
mode suprema and nine-dimensional coefficient are measured here in unit
frequency coordinates, where the spatial Jacobian cancels the outer mode
scales. -/
theorem wickVertexDyadic_unitCubePrice {N : ℕ} (C : WickVertexCubeFamily N)
    (d : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) {H : Hilbert} (S : Sectors H)
    {ħ s : ℝ} (hħ : ħ ≠ 0) (hs : 0 < s) (m cap : ℕ)
    (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (G : (Fin 9 → ℝ) → ℂ)
    (E Sq : Spectrum H) (wE wSq : ℝ)
    (B : (Fin 9 → ℕ) → Op H)
    (hB : ∀ n u v, ⟪u, B n v⟫_ℂ = wickVertexCubeTranslatedForm C
      (wickVertexCubeCoefficientLabels d i b n) S ħ m cap F u v)
    {A : ℝ} (hA : 0 ≤ A)
    (hCoeff : ∀ n, ‖relativeEntry_wickShell_normalizedCoeff
      (fun j => s * wickVertexCubeWidths (fun l => (2 : ℝ)^d l * (1 / (N : ℝ))) j) G n‖ ≤
      A * ∏ j, relativeEntry_wickShellCosineWeight (n j)) :
    let w := fun j => (2 : ℝ)^d j * (1 / (N : ℝ))
    let c := relativeEntry_wickShell_normalizedCoeff (wickVertexCubeWidths w) G
    let row (n : Fin 9 → ℕ) := (((s⁻¹ : ℝ) : ℂ) * c n) • B n +
      ((((s⁻¹ : ℝ) : ℂ) * c n) • B n).adjoint
    let M (j : Fin 3) := (Real.sqrt 2 / Real.sqrt (s*w j))^3
    let avg := relativeEntry_countOrderedAverages E Sq wE wSq (∑' n, row n) wickVertexPlateauWindow_integrable
    ‖((s*Real.sqrt s : ℝ) : ℂ) • avg‖ ≤ (∫ t, ‖wickVertexPlateauWindow t‖)^2 *
      (2 * |s⁻¹| * A * (Real.sqrt ((cap : ℝ)+1) * ((m : ℝ)+2) *
        ((Fintype.card (Spins 1) : ℝ) * M 0 * M 2))) *
      (∑' n : Fin 9 → ℕ, ∏ j, relativeEntry_wickShellCosineWeight (n j)) := by
  intro w c row M avg
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hw (j : Fin 3) : 0 < w j := by unfold w; positivity
  let L (j : Fin 3) := (Real.sqrt 2 / Real.sqrt (w j))^3
  let l := wickVertexCubeCoefficientLabels d i b
  have hL (j : Fin 3) : L j = (Real.sqrt s)^3 * M j := by
    unfold M L
    rw [Real.sqrt_mul hs.le]
    field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr (hw j)).ne']
  have hML (j : Fin 3) : 0 ≤ L j := by unfold L; positivity
  have hBnd (n : Fin 9 → ℕ) : ‖B n‖ ≤ relativeEntry_wickShellSeriesCost m cap (L 0) (L 2) := by
    obtain ⟨D, hD, hForm⟩ := relativeEntry_wickShellSeries_cutBound S hħ m cap
      (wickVertexCubeColumns C (l n) S) (wickVertexCubeSlot (l n) 1) F hF
      (C.amplitude (l n 0)) (C.amplitude (l n 2))
      (fun a => ae_of_all _ fun k => wickVertexDyadic_modeSup C (l n 0) k a)
      (fun a => ae_of_all _ fun k => wickVertexDyadic_modeSup C (l n 2) k a)
    have hEq : B n = D := by
      ext v
      apply ext_inner_left ℂ
      intro u
      exact (hB n u v).trans (hForm u v).symm
    exact (congrArg norm hEq).le.trans hD
  have hcp (n : Fin 9 → ℕ) : ‖c n‖ ≤ (A / (Real.sqrt s)^9) *
      ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
    have h := hCoeff n
    rw [wickVertexShellCoeff_scale hs (wickVertexCubeWidths w) (fun _ => hw _) G n,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h
  have hPrice := (relativeEntry_wickShell_signedOrdered_norm E Sq wE wSq
    wickVertexPlateauWindow_integrable B (L 0) (L 2) hBnd s⁻¹ c (by positivity : 0 ≤ A / (Real.sqrt s)^9) hcp).2
  have hScale : s*Real.sqrt s = (Real.sqrt s)^3 := by
    rw [pow_succ, Real.sq_sqrt hs.le]
  rw [norm_smul, Complex.norm_of_nonneg (by positivity), hScale]
  refine (mul_le_mul_of_nonneg_left hPrice (by positivity : 0 ≤ (Real.sqrt s)^3)).trans_eq ?_
  rw [abs_of_nonneg (hML 0), abs_of_nonneg (hML 2), hL 0, hL 2]
  field_simp [(Real.sqrt_pos.mpr hs).ne']

end QG.Scalar.Fields
