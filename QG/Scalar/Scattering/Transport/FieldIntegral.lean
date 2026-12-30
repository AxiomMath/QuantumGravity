import QG.Scalar.Scattering.Transport.FieldAction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Compact interval integration in the eventual norm closure of field families. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

private theorem fieldClose_integral_uIoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {P : Submodule ℂ (ℝ → E)} {out : Bool} (F : ℝ → ℝ → E)
    (hf : ∀ t, Continuous fun s => F s t) (hp : ∀ s, F s ∈ fieldClose out P)
    (hc : ∀ s (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ t in times out, ∀ r : ℝ, |r - s| < δ → ‖F r t - F s t‖ ≤ ε) (a b : ℝ) :
    (fun t => ∫ s in uIoc a b, F s t) ∈ fieldClose out P := by
  classical
  rw [← fieldClose_idem]
  intro ε hε
  let L := |b - a|
  let η := ε / (L + 1)
  have hL : 0 < L + 1 := by dsimp [L]; positivity
  have hη : 0 < η := div_pos hε hL
  choose d hd hosc using fun s => hc s η hη
  let U (s : ℝ) := Metric.ball s (d s)
  obtain ⟨S, hS⟩ := (isCompact_uIcc (a := a) (b := b)).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) (fun s _ => mem_iUnion.mpr ⟨s, Metric.mem_ball_self (hd s)⟩)
  let B (i : S) : Set ℝ := U i \ ⋃ j : {j : S // (j : ℝ) < (i : ℝ)}, U j.val
  have hB (i : S) : MeasurableSet (B i) :=
    Metric.isOpen_ball.measurableSet.diff (MeasurableSet.iUnion fun _ =>
      Metric.isOpen_ball.measurableSet)
  have hpartition (s : ℝ) (hs : s ∈ uIoc a b) : ∃! i : S, s ∈ B i := by
    let A := Finset.univ.filter (fun i : S => s ∈ U i)
    have hA : A.Nonempty := by
      obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.mp (hS (uIoc_subset_uIcc hs))
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩⟩
    obtain ⟨i, hi, hmin⟩ := A.exists_min_image (fun j : S => (j : ℝ)) hA
    have hiU := (Finset.mem_filter.mp hi).2
    refine ⟨i, ⟨hiU, ?_⟩, ?_⟩
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact (not_lt_of_ge (hmin j.val (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj⟩))) j.property
    · intro j hj
      by_contra hji
      have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩)
      have hlt := lt_of_le_of_ne hle (fun he => hji (Subtype.ext he.symm))
      exact hj.2 (mem_iUnion.mpr ⟨⟨i, hlt⟩, hiU⟩)
  let μ := (volume : Measure ℝ).restrict (uIoc a b)
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  have hμ : μ.real univ = L := by
    rw [show μ = volume.restrict (uIoc a b) from rfl, measureReal_restrict_apply_univ,
      measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  let G (t : ℝ) : ℝ → E := ∑ i : S, (B i).indicator (fun _ => F i t)
  let V : ℝ → E := ∑ i : S, (μ.real (B i) : ℂ) • F i
  have hV : V ∈ fieldClose out P :=
    (fieldClose out P).sum_mem fun i _ => (fieldClose out P).smul_mem _ (hp i)
  have hGi (t : ℝ) (i : S) : Integrable ((B i).indicator (fun _ => F i t)) μ :=
    (integrable_const _).indicator (hB i)
  have hG (t : ℝ) : Integrable (G t) μ :=
    integrable_finsetSum' _ (fun i _ => hGi t i)
  have hVintegral (t : ℝ) : ∫ r, G t r ∂μ = V t := by
    simp only [G, Finset.sum_apply]
    rw [integral_finsetSum Finset.univ (fun i _ => hGi t i)]
    simp only [V, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_indicator_const _ (hB i), RCLike.real_smul_eq_coe_smul (K := ℂ),
        RCLike.ofReal_eq_complex_ofReal]
  refine ⟨V, hV, ?_⟩
  filter_upwards [(eventually_all_finset S).mpr fun i _ => hosc i] with t ht
  have hnorm : ∀ᵐ s ∂μ, ‖F s t - G t s‖ ≤ η := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_uIoc (a := a) (b := b))]
      with s hs
    obtain ⟨i, hi, huniq⟩ := hpartition s hs
    have hGi_eq : G t s = F i t := by
      simp only [G, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · exact fun j _ hji => indicator_of_notMem (fun hj => hji (huniq j hj)) _
      · simp
    rw [hGi_eq]
    have hdist : |s - (i : ℝ)| < d i := by
      simpa only [U, Metric.mem_ball, Real.dist_eq] using hi.1
    exact ht i i.property s hdist
  change ‖(∫ s, F s t ∂μ) - V t‖ ≤ ε
  rw [← hVintegral t, ← integral_sub (hf t).integrableOn_uIoc (hG t)]
  calc
    _ ≤ η * μ.real univ := norm_integral_le_of_norm_le_const hnorm
    _ = η * L := by rw [hμ]
    _ ≤ η * (L + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
    _ = ε := div_mul_cancel₀ ε hL.ne'

/-- Continuous interval integrals preserve the eventual norm closure when
the integrand has eventual local oscillation bounds in its integration variable. -/
theorem fieldClose_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {P : Submodule ℂ (ℝ → E)} {out : Bool} (F : ℝ → ℝ → E)
    (hf : ∀ t, Continuous fun s => F s t) (hp : ∀ s, F s ∈ fieldClose out P)
    (hc : ∀ s (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ t in times out, ∀ r : ℝ, |r - s| < δ → ‖F r t - F s t‖ ≤ ε) (a b : ℝ) :
    (fun t => ∫ s in a..b, F s t) ∈ fieldClose out P := by
  have h := fieldClose_integral_uIoc F hf hp hc a b
  by_cases hab : a ≤ b
  · simpa only [intervalIntegral.integral_of_le hab, uIoc_of_le hab] using h
  · have hba := (lt_of_not_ge hab).le
    have hneg : (fun t => -(∫ s in uIoc a b, F s t)) ∈ fieldClose out P :=
      (fieldClose out P).neg_mem h
    simpa only [intervalIntegral.integral_of_ge hba, uIoc_of_ge hba] using hneg

end QG.Scalar.Scattering
