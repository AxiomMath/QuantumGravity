import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasQuantitativeCutoff
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! A compact cutoff extension of a locally smooth coefficient symbol,
with the exact scale factors in its derivative bound. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [HasContDiffBump E]

/-- The Leibniz bound for multiplication by the quantitative cutoff. -/
def regularHeatCutoffExtensionPrice (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [HasContDiffBump E] (a : ℝ) (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (a⁻¹ ^ i * regularHeatCutoffKernelPrice E i) * D (n - i)

/-- Leibniz bound using derivative norms of the cutoff at the scale
where it is applied. -/
def regularHeatCutoffExtensionBound (L D : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * L i * D (n - i)

omit [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A supplied cutoff with a controlled derivative profile gives a
compact extension on the same collar and preserves the symbol's zeros. -/
theorem regularHeatCutoff_extension_of_profile {K : Set E} {a : ℝ} (ha : 0 < a)
    {χ : E → ℝ} {k : ℕ} (hχ : ContDiff ℝ k χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ cthickening (3 * a) K) (hEq : EqOn χ 1 (cthickening a K))
    (L : ℕ → ℝ) (hL₀ : ∀ n, 0 ≤ L n)
    (hPrice : ∀ n ≤ k, ∀ x, ‖iteratedFDeriv ℝ n χ x‖ ≤ L n)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f (thickening (4 * a) K))
    (D : ℕ → ℝ) (hD₀ : ∀ n, 0 ≤ D n)
    (hD : ∀ n ≤ k, ∀ x ∈ thickening (4 * a) K, ‖iteratedFDeriv ℝ n f x‖ ≤ D n) :
    ∃ B : E → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      tsupport B ⊆ cthickening (3 * a) K ∧ EqOn B f (cthickening a K) ∧
      (∀ x, f x = 0 → B x = 0) ∧
      ∀ n ≤ k, ∀ x, ‖iteratedFDeriv ℝ n B x‖ ≤
        regularHeatCutoffExtensionBound L D n := by
  let B (x : E) := χ x * f x
  let U := thickening (4 * a) K
  have hU : IsOpen U := isOpen_thickening
  have hSub : cthickening (3 * a) K ⊆ U :=
    cthickening_subset_thickening' (by positivity) (by linarith) K
  have hOff (x : E) (hx : x ∉ U) : B =ᶠ[𝓝 x] (0 : E → ℝ) := by
    have hχOff : x ∉ tsupport χ := fun h => hx (hSub (hχs h))
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hχOff] with y hy
    have hZero : χ y = 0 := notMem_support.mp (fun h => hy (subset_closure h))
    simp only [B, hZero, zero_mul, Pi.zero_apply]
  have hB : ContDiff ℝ k B := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (hOff x hx)
  have hBs : tsupport B ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    by_contra h
    apply hx
    change χ x * f x = 0
    rw [notMem_support.mp h, zero_mul]
  refine ⟨B, hB, hχc.of_isClosed_subset isClosed_closure hBs, hBs.trans hχs, ?_, ?_, ?_⟩
  · intro x hx
    change χ x * f x = _
    rw [hEq hx]
    exact one_mul _
  · intro x hx
    simp [B, hx]
  · intro n hn x
    unfold regularHeatCutoffExtensionBound
    by_cases hx : x ∈ U
    · have hProduct := norm_iteratedFDerivWithin_mul_le (s := U) hχ.contDiffOn hf
        hU.uniqueDiffOn hx (n := n) (by exact_mod_cast hn)
      have hFull (g : E → ℝ) (i : ℕ) :
          iteratedFDerivWithin ℝ i g U x = iteratedFDeriv ℝ i g x :=
        iteratedFDerivWithin_of_isOpen i hU hx
      simp only [hFull] at hProduct
      refine hProduct.trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' : n - i ≤ k := (Nat.sub_le _ _).trans hn
      have hi : i ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
      have hTerm := mul_le_mul (hPrice i hi x) (hD (n - i) hi' x hx)
        (norm_nonneg _) (hL₀ i)
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hTerm (Nat.cast_nonneg (n.choose i))
    · have hZero : iteratedFDeriv ℝ n B x = 0 := by
        simpa using ((hOff x hx).iteratedFDeriv ℝ n).eq_of_nhds
      rw [hZero, norm_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hL₀ i)) (hD₀ _)

/-- A thickness (4a) and the local derivative bounds (D) suffice
for the compact extension. Zeros of the symbol remain zeros after
multiplication by the cutoff. -/
theorem regularHeatCutoff_extension {K : Set E} (hK : IsCompact K) {a : ℝ} (ha : 0 < a)
    {f : E → ℝ} (k : ℕ) (hf : ContDiffOn ℝ k f (thickening (4 * a) K))
    (D : ℕ → ℝ) (hD₀ : ∀ n, 0 ≤ D n)
    (hD : ∀ n ≤ k, ∀ x ∈ thickening (4 * a) K, ‖iteratedFDeriv ℝ n f x‖ ≤ D n) :
    ∃ B : E → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      tsupport B ⊆ cthickening (3 * a) K ∧ EqOn B f (cthickening a K) ∧
      (∀ x, f x = 0 → B x = 0) ∧
      ∀ n ≤ k, ∀ x, ‖iteratedFDeriv ℝ n B x‖ ≤
        regularHeatCutoffExtensionPrice E a D n := by
  obtain ⟨χ, hχ, hχc, hχs, hEq, hPrice⟩ := regularHeatCutoff_quantitative hK ha
  let L n := a⁻¹ ^ n * regularHeatCutoffKernelPrice E n
  have hL₀ (n : ℕ) : 0 ≤ L n :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _) (regularHeatCutoffKernelPrice_nonneg E n)
  exact regularHeatCutoff_extension_of_profile ha (hχ k) hχc hχs hEq L hL₀
    (fun n _ x => hPrice n x) hf D hD₀ hD

end QG.Scalar.Fields
