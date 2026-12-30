import QG.Scalar.Fields.Newton.Spin.HighSpinMovingInsert
import QG.Scalar.Fields.Newton.Spin.NewtonSpinBinomial

/-! Binomial coefficients continuous in operator norm along a moving amplitude. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson
open private spin_binomial_subsets from QG.Scalar.Fields.Newton.Spin.NewtonSpinBinomial

set_option autoImplicit false

/-- A continuous path of fixed amplitudes in the one-body ball admits a binomial expansion
whose coefficient operators are continuous in norm and uniformly bounded in time and degree. -/
theorem high_spin_moving_binomial (k : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ {f : ℝ → Amp} (hf : ∀ t, Amplitude (f t)),
      Continuous (fun t => ampLp (f t)) → (∀ t, normAmp (f t) ≤ B) →
      ∃ U : (l : ℕ) → ℝ → NewtonSpin l →L[ℂ] NewtonSpin k,
        (∀ l, Continuous (U l)) ∧ (∀ l t, ‖U l t‖ ≤ C) ∧
          ∀ t {g : Amp} (hg : Amplitude g) (r : ℝ),
            newtonSpinProduct k (amplitude_add (hf t) (line_valid hg r)) =
              ∑ l ∈ Finset.range (k + 1), ((r : ℂ) ^ l) • U l t (newtonSpinProduct l hg) := by
  let C := (2 : ℝ) ^ k * B ^ k
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hB)
  refine ⟨C, hC, ?_⟩
  intro f hf hc hfB
  have hInsert (l : ℕ) (s : Finset (Fin k)) :
      ∃ I : ℝ → NewtonSpin l →L[ℂ] NewtonSpin k, Continuous I ∧ (∀ t, ‖I t‖ ≤ B ^ k) ∧
        (s.card = l → ∀ t {g : Amp} (hg : Amplitude g),
          I t (newtonSpinProduct l hg) = newtonSpinMixed s (hf t) hg) := by
    by_cases hs : s.card = l
    · obtain ⟨I, hContinuous, hI, hApply⟩ := high_spin_moving_insert s hs hf hc
      refine ⟨I, hContinuous, fun t => (hI t).trans ?_, fun _ => hApply⟩
      exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hfB t) _).trans
        (pow_le_pow_right₀ hB (Nat.sub_le _ _))
    · exact ⟨fun _ => 0, continuous_const, fun _ => by
        rw [norm_zero]
        exact pow_nonneg (zero_le_one.trans hB) _, fun h => (hs h).elim⟩
  choose I hContinuous hI hApply using hInsert
  let slots (l : ℕ) := (Finset.univ : Finset (Fin k)).powersetCard l
  let U (l : ℕ) (t : ℝ) : NewtonSpin l →L[ℂ] NewtonSpin k := ∑ s ∈ slots l, I l s t
  refine ⟨U, fun l => continuous_finsetSum _ fun s _ => hContinuous l s, ?_, ?_⟩
  · intro l t
    have hCard : (slots l).card ≤ 2 ^ k := by
      dsimp only [slots]
      rw [Finset.powersetCard_eq_filter]
      simpa only [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.filter_subset (fun s : Finset (Fin k) => s.card = l)
          (Finset.univ : Finset (Fin k)).powerset)
    calc
      ‖U l t‖ ≤ ∑ s ∈ slots l, ‖I l s t‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ slots l, B ^ k := Finset.sum_le_sum fun s _ => hI l s t
      _ = ((slots l).card : ℝ) * B ^ k := by simp
      _ ≤ C := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
        (pow_nonneg (zero_le_one.trans hB) _)
  · intro t g hg r
    let subsets := (Finset.univ : Finset (Fin k)).powerset
    let term (s : Finset (Fin k)) := (r : ℂ) ^ s.card • newtonSpinMixed s (hf t) hg
    have hCount (s : Finset (Fin k)) (_ : s ∈ subsets) : s.card ∈ Finset.range (k + 1) := by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ s)))
    calc
      _ = ∑ s ∈ subsets, term s := spin_binomial_subsets k (hf t) hg r
      _ = ∑ l ∈ Finset.range (k + 1), ∑ s ∈ slots l, term s := by
        simp only [slots, Finset.powersetCard_eq_filter]
        exact (Finset.sum_fiberwise_of_maps_to hCount term).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l _
        simp only [U, _root_.sum_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        have hCard := (Finset.mem_powersetCard.mp hs).2
        rw [hApply l s hCard t hg]
        simp only [term, hCard]

end QG.Scalar.Fields
