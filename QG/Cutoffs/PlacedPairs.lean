import QG.Cutoffs.PlacedTerms
import QG.Approximation.FiniteNets.Coupled

/-! Compact uniform bounds on transported columns and their
scalar pairings. The constants may depend on the limiting runs
and compact test. They precede the two external box radii. -/

noncomputable section
open Filter
open scoped InnerProductSpace
namespace QG.Cutoffs
open ScalarModel
open QG.Approximation hiding Pattern

private theorem boundedCoupling {E : Type} [NormedAddCommGroup E]
    {x y : E} {j : ℕ} {B M : ℝ} (hj : 0 < j) (hy : ‖y‖ ≤ B)
    (h : dist x y ≤ M * (j : ℝ)⁻¹) :
    Coupled (j : ℝ)⁻¹ (|B| + |M| + 1) x y := by
  have hi : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  have hx := h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [dist_eq_norm,mul_comm] at hx
  have hm := hx.trans (mul_le_of_le_one_left (abs_nonneg _) hi)
  have hb := hy.trans (le_abs_self _)
  have hl : |M| ≤ |B| + |M| + 1 := by linarith [abs_nonneg B]
  refine ⟨?_,?_,hx.trans (mul_le_mul_of_nonneg_left hl (by positivity))⟩
  · linarith [norm_sub_norm_le x y]
  · linarith [abs_nonneg M]

variable {c : Constants} {P : WeightedAxes} {C : Continuum c.hbar} {Z : Values C.H}
    {F : TestLists} {m : ℕ → ℕ} (S : Selected c P Z F)
    (b : TestedSeries c P S.bands S.request m) (hz : Runs C.D Z)
    {n : ℕ} {K : Set (Sample n)}

include hz

theorem placedCoupling (L : Terms n) (hK : IsCompact K) :
    ∃ B > 0, ∀ g s, ∀ᶠ i in Setting.removal g s b.series.threshold,
      let a := site i
      let j := eligibleAt S.m (counts a)
      0 < j ∧ ∀ l, allowedAt b.series.threshold a l → ∀ z ∈ K,
        Coupled (j:ℝ)⁻¹ B (S.here a (combine ((testedData b).atLevel a l) L z))
          (combine Z L z) := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hz.combineContinuous L hK)
  refine ⟨|M| + |coefficientSum L| + 1,by positivity,fun g s => ?_⟩
  filter_upwards [placedTerms S b g s L hK] with i hi
  exact ⟨hi.1,fun l hl z ht => boundedCoupling hi.1 (hM z ht) (hi.2 l hl z ht)⟩

/-- Use M itself for the Hilbert inner product or prepend an energy
letter to M for the polarized form of the two derivative columns. -/
theorem placedPair (L M : Terms n) (hK : IsCompact K) :
    ∃ B > 0, ∀ g s, ∀ᶠ i in Setting.removal g s b.series.threshold,
      let a := site i
      let j := eligibleAt S.m (counts a)
      0 < j ∧ ∀ l, allowedAt b.series.threshold a l → ∀ z ∈ K,
        let X := (testedData b).atLevel a l
        Coupled (j:ℝ)⁻¹ B ⟪combine X L z,combine X M z⟫_ℂ
          ⟪combine Z L z,combine Z M z⟫_ℂ := by
  obtain ⟨A,ha,hx⟩ := placedCoupling S b hz L hK
  obtain ⟨B,hb,hy⟩ := placedCoupling S b hz M hK
  refine ⟨2*A*B,by positivity,fun g s => ?_⟩
  filter_upwards [hx g s,hy g s] with i hi hj
  refine ⟨hi.1,fun l hl z ht => ?_⟩
  have h := (hi.2 l hl z ht).inner (hj.2 l hl z ht)
  rwa [LinearIsometryEquiv.inner_map_map] at h

end QG.Cutoffs
