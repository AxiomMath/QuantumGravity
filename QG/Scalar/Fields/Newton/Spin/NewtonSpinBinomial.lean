import QG.Scalar.Fields.Newton.Spin.NewtonSpinInsert

/-! Binomial expansion of the Cartesian coherent product with bounded coefficients. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private spin_prod_split from QG.Scalar.Fields.Newton.Spin.NewtonSpinInsert

set_option autoImplicit false

private theorem spin_binomial_subsets (k : ℕ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (r : ℝ) :
    newtonSpinProduct k (amplitude_add hf (line_valid hg r)) =
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
        (r : ℂ) ^ s.card • newtonSpinMixed s hf hg := by
  let subsets := (Finset.univ : Finset (Fin k)).powerset
  let term (s : Finset (Fin k)) := (r : ℂ) ^ s.card • newtonSpinMixed s hf hg
  have hTerm (s : Finset (Fin k)) : ∀ᵐ q : Shell k ∂volume, ∀ i : Spins k,
      term s q i = (r : ℂ) ^ s.card * ∏ j, if j ∈ s then g (q j) (i j) else f (q j) (i j) := by
    filter_upwards [Lp.coeFn_smul ((r : ℂ) ^ s.card) (newtonSpinMixed s hf hg),
      newtonSpinMixed_ae_eq s hf hg] with q hq hMixed
    intro i
    change (((r : ℂ) ^ s.card • newtonSpinMixed s hf hg) : NewtonSpin k) q i = _
    rw [hq, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hMixed i]
  apply Lp.ext
  filter_upwards [newtonSpinProduct_ae_eq k (amplitude_add hf (line_valid hg r)),
    Lp.coeFn_fun_finsetSum subsets term, (Finset.eventually_all subsets).mpr (fun s _ => hTerm s)]
      with q hProduct hSum hTerms
  apply PiLp.ext
  intro i
  change newtonSpinProduct k (amplitude_add hf (line_valid hg r)) q i =
    WithLp.ofLp ((∑ s ∈ subsets, term s) q) i
  rw [hSum, WithLp.ofLp_sum, Finset.sum_apply, hProduct i]
  calc
    _ = ∏ j, ((r : ℂ) * g (q j) (i j) + f (q j) (i j)) := by
      apply Finset.prod_congr rfl
      intro j _
      simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul] using
        add_comm (f (q j) (i j)) ((r : ℂ) * g (q j) (i j))
    _ = _ := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro s hs
      rw [hTerms s hs, spin_prod_split, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]

/-- The binomial coefficients act as bounded maps on the full input
spin sectors. Their common bound is uniform on the indicated ball of
fixed amplitudes, for all directions and real parameters. -/
theorem newton_spin_binomial (k : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ {f : Amp} (hf : Amplitude f), normAmp f ≤ B →
      ∃ U : (l : ℕ) → NewtonSpin l →L[ℂ] NewtonSpin k, (∀ l, ‖U l‖ ≤ C) ∧
        ∀ {g : Amp} (hg : Amplitude g) (r : ℝ),
          newtonSpinProduct k (amplitude_add hf (line_valid hg r)) =
            ∑ l ∈ Finset.range (k + 1), ((r : ℂ) ^ l) • U l (newtonSpinProduct l hg) := by
  let C := (2 : ℝ) ^ k * B ^ k
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hB)
  refine ⟨C, hC, ?_⟩
  intro f hf hfB
  have hInsert (l : ℕ) (s : Finset (Fin k)) :
      ∃ I : NewtonSpin l →L[ℂ] NewtonSpin k, ‖I‖ ≤ B ^ k ∧
        (s.card = l → ∀ {g : Amp} (hg : Amplitude g), I (newtonSpinProduct l hg) =
          newtonSpinMixed s hf hg) := by
    by_cases hs : s.card = l
    · obtain ⟨I, hI, hApply⟩ := newton_spin_insert s hs hf
      refine ⟨I, hI.trans ?_, fun _ => hApply⟩
      exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hfB _).trans
        (pow_le_pow_right₀ hB (Nat.sub_le _ _))
    · exact ⟨0, by rw [norm_zero]; exact pow_nonneg (zero_le_one.trans hB) _, fun h => (hs h).elim⟩
  choose I hI hApply using hInsert
  let slots (l : ℕ) := (Finset.univ : Finset (Fin k)).powersetCard l
  let U (l : ℕ) : NewtonSpin l →L[ℂ] NewtonSpin k := ∑ s ∈ slots l, I l s
  refine ⟨U, fun l => ?_, fun {g} hg r => ?_⟩
  · have hCard : (slots l).card ≤ 2 ^ k := by
      dsimp only [slots]
      rw [Finset.powersetCard_eq_filter]
      simpa only [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.filter_subset (fun s : Finset (Fin k) => s.card = l)
          (Finset.univ : Finset (Fin k)).powerset)
    calc
      ‖U l‖ ≤ ∑ s ∈ slots l, ‖I l s‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ slots l, B ^ k := Finset.sum_le_sum fun s _ => hI l s
      _ = ((slots l).card : ℝ) * B ^ k := by simp
      _ ≤ C := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
        (pow_nonneg (zero_le_one.trans hB) _)
  · let subsets := (Finset.univ : Finset (Fin k)).powerset
    let term (s : Finset (Fin k)) := (r : ℂ) ^ s.card • newtonSpinMixed s hf hg
    have hCount (s : Finset (Fin k)) (_ : s ∈ subsets) : s.card ∈ Finset.range (k + 1) := by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ s)))
    calc
      _ = ∑ s ∈ subsets, term s := spin_binomial_subsets k hf hg r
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
        rw [hApply l s hCard hg]
        simp only [term, hCard]

end QG.Scalar.Fields
