import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeProjection
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesMajorant
import Mathlib.Analysis.Real.Pi.Bounds

/-! Product decay from the full rectangular mixed derivative bound. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine
open private wickShellHeadCoeff from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesProduct

private theorem wickShell_cubeMem_cons {d : ℕ} {y : Fin d → ℝ}
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∀ j, (Fin.cons z y : Fin (d+1) → ℝ) j ∈ Icc (0 : ℝ) 1 := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [hz, hy]

private theorem wickShell_cosineWeight_positiveMode {n : ℕ} (hn : n ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) :
    6 * M / ((n : ℝ) * Real.pi)^2 ≤
      24 * M * relativeEntry_wickShellCosineWeight n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnπ : (n : ℝ) ≤ (n : ℝ) * Real.pi :=
    le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])
  have hlin : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) * Real.pi) := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) + 1) hlin 2
  have hsq' : ((n : ℝ) + 1)^2 ≤ 4 * ((n : ℝ) * Real.pi)^2 := by
    simpa only [mul_pow, (by norm_num : (2 : ℝ)^2 = 4)] using hsq
  unfold relativeEntry_wickShellCosineWeight
  rw [Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (6 * M) * (4 * ((n : ℝ) * Real.pi)^2) :=
      mul_le_mul_of_nonneg_left hsq' (by positivity)
    _ = _ := by ring

private theorem wickShell_projectDerivative_bound {d : ℕ}
    {f : (Fin (d+1) → ℝ) → ℂ} (J : WickShellRectangularDerivatives f)
    {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ a x, (∀ j, x j ∈ Icc (0 : ℝ) 1) → ‖J.jet a x‖ ≤ M)
    (n : ℕ) (a : Fin d → Fin 3) (y : Fin d → ℝ)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) :
    ‖(relativeEntry_wickShell_projectDerivatives J n).jet a y‖ ≤
      24 * M * relativeEntry_wickShellCosineWeight n := by
  let g := fun z => J.jet (Fin.cons 0 a) (Fin.cons z y)
  let dg := fun z => J.jet (Fin.cons 1 a) (Fin.cons z y)
  let ddg := fun z => J.jet (Fin.cons 2 a) (Fin.cons z y)
  change ‖(if n = 0 then (1 : ℂ) else 2) * relativeEntry_wickShellCosineCoeff g n‖ ≤ _
  by_cases hn : n = 0
  · subst n
    simp only [ite_true, one_mul]
    have h0 : ‖relativeEntry_wickShellCosineCoeff g 0‖ ≤ M := by
      unfold relativeEntry_wickShellCosineCoeff
      have H := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := M)
        (f := fun z => g z * wickShellCosine 0 z) (fun z hz => by
          have hz' : z ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using hz)
          simp only [wickShellCosine, Nat.cast_zero, zero_mul, Real.cos_zero,
            Complex.ofReal_one, mul_one]
          exact hJ _ _ (wickShell_cubeMem_cons hy hz'))
      simpa using H
    refine h0.trans ?_
    norm_num [relativeEntry_wickShellCosineWeight]
    linarith
  · rw [ite_eq_right hn, norm_mul, Complex.norm_ofNat]
    obtain ⟨hg, hdg, hddg⟩ := relativeEntry_wickShell_headDerivatives J a y
    have hb : ∀ z ∈ Icc (0 : ℝ) 1, ‖ddg z‖ ≤ M :=
      fun z hz => hJ _ _ (wickShell_cubeMem_cons hy hz)
    have h1 : ‖dg 1‖ ≤ M := hJ _ _ (wickShell_cubeMem_cons hy (by norm_num))
    have h0 : ‖dg 0‖ ≤ M := hJ _ _ (wickShell_cubeMem_cons hy (by norm_num))
    have hIBP := relativeEntry_wickShellCosineCoeff_bound g dg ddg hg hdg hddg hb hn
    calc
      _ ≤ 2 * ((‖dg 1‖ + ‖dg 0‖ + M) / ((n : ℝ) * Real.pi)^2) :=
        mul_le_mul_of_nonneg_left hIBP (by norm_num)
      _ ≤ 6 * M / ((n : ℝ) * Real.pi)^2 := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith
      _ ≤ _ := wickShell_cosineWeight_positiveMode hn hM

/-- Two integrations by parts in every positive frequency, retaining both
faces, give the product inverse-square bound. The derivative family
contains each mixed partial with at most two differentiations per
coordinate. The coefficient is the one in the closed-cube series. -/
theorem relativeEntry_wickShell_derivativeDecay {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (J : WickShellRectangularDerivatives f) {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ a x, (∀ j, x j ∈ Icc (0 : ℝ) 1) → ‖J.jet a x‖ ≤ M)
    (n : Fin d → ℕ) :
    ‖relativeEntry_wickShellCubeCoeff f n‖ ≤
      (24 : ℝ)^d * M * ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
  induction d generalizing M with
  | zero =>
    simp only [relativeEntry_wickShellCubeCoeff, pow_zero, one_mul, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    rw [← J.zero]
    exact hJ _ _ (fun j => Fin.elim0 j)
  | succ d ih =>
    let Jn := relativeEntry_wickShell_projectDerivatives J (n 0)
    let W := relativeEntry_wickShellCosineWeight (n 0)
    have hW : 0 ≤ W := by unfold W relativeEntry_wickShellCosineWeight; positivity
    have hRest := ih Jn (M := 24 * M * W) (by positivity)
      (fun a x hx => wickShell_projectDerivative_bound J hM hJ (n 0) a x hx) (Fin.tail n)
    change ‖relativeEntry_wickShellCubeCoeff (wickShellHeadCoeff f (n 0)) (Fin.tail n)‖ ≤ _
    refine hRest.trans_eq ?_
    rw [Fin.prod_univ_succ, pow_succ]
    simp only [W, Fin.tail]
    ring

end QG.Scalar.Fields
