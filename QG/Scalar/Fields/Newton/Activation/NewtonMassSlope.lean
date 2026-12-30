import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsBound
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Uniform slopes of the mass-subtraction symbol and its smooth cutoff. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private smoothTransition_deriv_bounded from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsBound
open private movingOrderedWaitHardCapProfile_bounds movingOrderedWaitHardCapProfile_zero
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

set_option autoImplicit false

/-- A global slope bound for the smooth transition. -/
theorem newton_transition_slope : ∃ K ≥ (0 : ℝ), ∀ s t : ℝ,
    |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s - t| := by
  obtain ⟨K, hK, hD⟩ := smoothTransition_deriv_bounded
  have hDiff := Real.smoothTransition.contDiff.differentiable_one
  exact ⟨K, hK, fun s t => by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hDiff x)
        (fun x _ => by simpa only [Real.norm_eq_abs] using hD x)
        (mem_univ t) (mem_univ s)⟩

private theorem massProfile_slope (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ (0 : ℝ), ∀ s t : ℝ,
      |movingOrderedWaitTaylorMassProfile c a s - movingOrderedWaitTaylorMassProfile c a t| ≤
        C * |s - t| := by
  let f := movingOrderedWaitTaylorMassProfile c a
  let d : ℝ := 5 / 8 * (c.mass * a)
  let u : ℝ := 7 / 4 * (c.mass * a)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hd : 0 < d := by dsimp [d]; positivity
  have hSupport : Function.support f ⊆ Icc d u := fun t ht =>
    Ioo_subset_Icc_self (movingOrderedWaitTaylorMassProfile_support c ha ht)
  have hs : tsupport f ⊆ Icc d u := closure_minimal hSupport isClosed_Icc
  have hSmooth : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hd] with t ht
      exact not_not.mp (fun hne => (not_le_of_gt ht) (hSupport hne).1)
    · have hId : ContDiff ℝ 1 (fun t : ℝ => t / c.mass) := contDiff_id.div_const _
      change ContDiffAt ℝ 1 (fun t : ℝ => AnnularFrame.chi (t / c.mass / a) / (t / c.mass)) x
      exact (((AnnularFrame.chi_smooth 1).comp (hId.div_const a)).contDiffAt).div
        hId.contDiffAt (div_ne_zero hx hm.ne')
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := d) (b := u)).exists_bound_of_continuousOn
    hSmooth.continuous_deriv_one.continuousOn
  have hD (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : ‖deriv f t‖ ≤ max 0 B := by
    by_cases ht : t ∈ Icc d u
    · exact (hB t ht).trans (le_max_right _ _)
    · rw [deriv_of_notMem_tsupport (fun ht' => ht (hs ht')), norm_zero]
      exact le_max_left _ _
  exact ⟨max 0 B, le_max_left _ _, fun s t => by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hSmooth.differentiable_one x) hD (mem_univ t) (mem_univ s)⟩

/-- The mass symbol has a slope bound independent of the width of the upper
energy cutoff. The cutoff varies only where the subtraction is of that width. -/
theorem newton_mass_slope (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ K ≥ (0 : ℝ), ∀ {σ : ℝ}, 0 < σ → ∀ (E A e b : ℝ), 0 ≤ A → 0 ≤ b →
      let F := movingMassGateSymbol (movingOrderedWaitTaylorMassProfile c a)
        movingOrderedWaitHardCapProfile 1 σ
      |F E A - F e b| ≤ K * (|E - e| + |A - b|) := by
  obtain ⟨C, hC, hf⟩ := massProfile_slope c ha
  obtain ⟨M, hM, hT⟩ := newton_transition_slope
  refine ⟨2 * C + 2 * M * C, by positivity, ?_⟩
  intro σ hσ
  let f := movingOrderedWaitTaylorMassProfile c a
  let g (t : ℝ) := movingOrderedWaitHardCapProfile (t / σ)
  let F := movingMassGateSymbol f movingOrderedWaitHardCapProfile 1 σ
  have hcap (t : ℝ) : g t ∈ Icc (0 : ℝ) 1 := movingOrderedWaitHardCapProfile_bounds _
  have hcapDiff (A b : ℝ) : |g A - g b| ≤ M * (|A - b| / σ) := by
    have h := hT (2 - A / σ) (2 - b / σ)
    rw [show (2 - A / σ) - (2 - b / σ) = -((A - b) / σ) by ring,
      abs_neg, abs_div, abs_of_pos hσ] at h
    exact h
  have hOrdered (E A e b : ℝ) (hb : 0 ≤ b) (hba : b ≤ A) :
      |F E A - F e b| ≤ (2 * C + 2 * M * C) * (|E - e| + |A - b|) := by
    have hprod : |(g A - g b) * (f (e - b) - f e)| ≤ 2 * M * C * |A - b| := by
      by_cases hB : 2 * σ ≤ b
      · have hgb : g b = 0 := movingOrderedWaitHardCapProfile_zero _
          ((le_div_iff₀ hσ).2 hB)
        have hgA : g A = 0 := movingOrderedWaitHardCapProfile_zero _
          ((le_div_iff₀ hσ).2 (hB.trans hba))
        rw [hgb, hgA, sub_self, zero_mul, abs_zero]
        positivity
      · have hfb := hf (e - b) e
        rw [show e - b - e = -b by ring, abs_neg, abs_of_nonneg hb] at hfb
        have hratio : b / σ ≤ 2 := (div_le_iff₀ hσ).2 (le_of_not_ge hB)
        rw [abs_mul]
        calc
          |g A - g b| * |f (e - b) - f e| ≤ (M * (|A - b| / σ)) * (C * b) :=
            mul_le_mul (hcapDiff A b) hfb (abs_nonneg _) (by positivity)
          _ = (b / σ) * (M * C * |A - b|) := by ring
          _ ≤ 2 * (M * C * |A - b|) := mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = 2 * M * C * |A - b| := by ring
    have hEnergy : |(1 - g A) * (f E - f e)| ≤ C * |E - e| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hcap A).2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hcap A).1)).trans (hf E e)
    have hShift : |g A * (f (E - A) - f (e - b))| ≤ C * (|E - e| + |A - b|) := by
      rw [abs_mul, abs_of_nonneg (hcap A).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hcap A).2).trans ((hf _ _).trans ?_)
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [show E - A - (e - b) = (E - e) - (A - b) by ring] using
        (by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (E - e) 0 (A - b))
    have hSplit : F E A - F e b =
        (1 - g A) * (f E - f e) + g A * (f (E - A) - f (e - b)) +
          (g A - g b) * (f (e - b) - f e) := by
      simp only [F, g, movingMassGateSymbol, div_one, one_mul]
      ring
    rw [hSplit]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hEnergy hShift)) hprod)
      |>.trans ?_
    calc
      C * |E - e| + C * (|E - e| + |A - b|) + 2 * M * C * |A - b|
          ≤ C * (|E - e| + |A - b|) + C * (|E - e| + |A - b|) +
            2 * M * C * (|E - e| + |A - b|) := by
              gcongr <;> linarith [abs_nonneg (E - e), abs_nonneg (A - b)]
      _ = _ := by ring
  intro E A e b hA hb
  change |F E A - F e b| ≤ _
  by_cases hba : b ≤ A
  · exact hOrdered E A e b hb hba
  · simpa only [abs_sub_comm] using hOrdered e b E A hA (le_of_not_ge hba)

end QG.Scalar.Fields
