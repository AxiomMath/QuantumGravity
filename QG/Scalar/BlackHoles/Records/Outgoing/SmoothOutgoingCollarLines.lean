import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalPhaseFamilies
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A nonstationary phase on a finite strip gives the same uniform
all-order bound as the existing full-line phase interface. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Interval

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH

private def cutoff (t : ℝ) : ℝ :=
  Real.smoothTransition ((16 / 7) * (1 - (t / 2) ^ 2))

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_id.div_const (2 : ℝ)).pow 2)))

private theorem cutoff_one {t : ℝ} (ht : t ∈ Icc (-(3/2) : ℝ) (3/2)) : cutoff t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : t ^ 2 ≤ (3/2 : ℝ) ^ 2 := by
    have he := mul_nonneg (show 0 ≤ (3/2 : ℝ) - t by linarith [ht.2])
      (show 0 ≤ (3/2 : ℝ) + t by linarith [ht.1])
    nlinarith only [he]
  nlinarith only [hsq]

private theorem cutoff_zero {t : ℝ} (ht : 2 ≤ |t|) : cutoff t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (2 : ℝ) ^ 2 ≤ t ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ht 2
  nlinarith only [hsq]

private theorem cutoff_range (t : ℝ) : cutoff t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private def squish (t : ℝ) : ℝ := ∫ x in 0..t, cutoff x

private theorem squish_hasDerivAt (t : ℝ) : HasDerivAt squish (cutoff t) t :=
  intervalIntegral.integral_hasDerivAt_right (cutoff_smooth.continuous.intervalIntegrable 0 t)
    (cutoff_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
    cutoff_smooth.continuous.continuousAt

private theorem squish_smooth : ContDiff ℝ ∞ squish :=
  contDiff_infty_iff_deriv.mpr
    ⟨fun t => (squish_hasDerivAt t).differentiableAt,
      (show deriv squish = cutoff from funext fun t => (squish_hasDerivAt t).deriv) ▸ cutoff_smooth⟩

private theorem squish_eq {t : ℝ} (ht : t ∈ Icc (-(3/2) : ℝ) (3/2)) : squish t = t := by
  unfold squish
  calc
    _ = ∫ x in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact cutoff_one ((uIcc_subset_Icc (by norm_num) ht) hx)
    _ = t := by simp

private theorem squish_bound_small {t : ℝ} (ht : |t| ≤ 2) : |squish t| ≤ 2 := by
  unfold squish
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ 1 * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x _ => by rw [Real.norm_of_nonneg (cutoff_range x).1]; exact (cutoff_range x).2)
    _ ≤ 2 := by simpa

private theorem squish_bound (t : ℝ) : squish t ∈ Icc (-2 : ℝ) 2 := by
  apply abs_le.mp
  by_cases ht : |t| ≤ 2
  · exact squish_bound_small ht
  · let e : ℝ := if 0 ≤ t then 2 else -2
    have he : |e| ≤ 2 := by by_cases h : 0 ≤ t <;> simp [e, h]
    have hz : ∫ x in e..t, cutoff x = 0 := by
      calc
        _ = ∫ x in e..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          apply cutoff_zero
          by_cases h : 0 ≤ t
          · have ht' : 2 ≤ t := by simpa [abs_of_nonneg h] using (le_of_not_ge ht)
            rw [show e = 2 by simp [e, h], uIcc_of_le ht'] at hx
            exact hx.1.trans (le_abs_self _)
          · have ht' : t ≤ -2 := by
              have hneg := lt_of_not_ge h
              have habs := le_of_not_ge ht
              rw [abs_of_neg hneg] at habs
              linarith
            rw [show e = -2 by simp [e, h], uIcc_of_ge ht'] at hx
            linarith only [hx.2, neg_le_abs x]
        _ = 0 := by simp
    have heq : squish t = squish e := by
      unfold squish
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (cutoff_smooth.continuous.intervalIntegrable 0 e)
        (cutoff_smooth.continuous.intervalIntegrable e t), hz, add_zero]
    rw [heq]
    exact squish_bound_small he

/-- A compact smooth family needs a positive phase derivative only on the
enlarged support interval. Its continuation is smooth and strictly
increasing on the whole line. -/
theorem strip_phase_family_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O K : Set P} (ho : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {φ : P × ℝ → ℝ} {A : P × ℝ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (O ×ˢ Ioo (-3 : ℝ) 3))
    (hA : ContDiffOn ℝ ∞ A (O ×ˢ univ))
    (hpositive : ∀ p ∈ O, ∀ t ∈ Icc (-2 : ℝ) 2, 0 < deriv (fun s => φ (p, s)) t)
    (hsupport : ∀ p ∈ K, tsupport (fun x => A (p, x)) ⊆ Ioo (-(3/2 : ℝ)) (3/2))
    (n : ℕ) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ L > 0,
      ‖∫ t in -(3/2 : ℝ)..(3/2), A (p, t) * cis (L * φ (p, t))‖ ≤ C / L ^ n := by
  let ψ (pt : P × ℝ) := φ (pt.1, squish pt.2) + pt.2 - squish pt.2
  have hsmall {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) : t ∈ Ioo (-3 : ℝ) 3 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs : ContDiff ℝ ∞ (fun pt : P × ℝ => (pt.1, squish pt.2)) :=
    contDiff_fst.prodMk (squish_smooth.comp contDiff_snd)
  have hψ : ContDiffOn ℝ ∞ ψ (O ×ˢ univ) :=
    ((hφ.comp hs.contDiffOn (fun pt hpt => ⟨hpt.1, hsmall (squish_bound pt.2)⟩)).add
      contDiff_snd.contDiffOn).sub (squish_smooth.comp contDiff_snd).contDiffOn
  have hne : ∀ p ∈ O, ∀ t, deriv (fun s => ψ (p, s)) t ≠ 0 := by
    intro p hp t
    have hφline : ContDiffOn ℝ ∞ (fun s => φ (p,s)) (Ioo (-3 : ℝ) 3) :=
      hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun s hs => ⟨hp, hs⟩)
    have hder := ((hφline.differentiableOn (by simp) _
      (hsmall (squish_bound t))).differentiableAt
        (isOpen_Ioo.mem_nhds (hsmall (squish_bound t)))).hasDerivAt
    have hcomp := (hder.comp t (squish_hasDerivAt t)).add (hasDerivAt_id' t)
    have hfull : HasDerivAt (fun s => φ (p, squish s) + s - squish s)
        (deriv (fun s => φ (p, s)) (squish t) * cutoff t + 1 - cutoff t) t :=
      hcomp.sub (squish_hasDerivAt t)
    have hv : 0 < deriv (fun s => φ (p, s)) (squish t) := hpositive p hp _ (squish_bound t)
    change deriv (fun s => φ (p, squish s) + s - squish s) t ≠ 0
    rw [hfull.deriv]
    by_cases ht : cutoff t = 0
    · simp [ht]
    · have hc : 0 < cutoff t := lt_of_le_of_ne (cutoff_range t).1 (Ne.symm ht)
      have hm := mul_pos hv hc
      linarith [(cutoff_range t).2]
  obtain ⟨C, hC, bound⟩ := optical_phase_family_integral_bound (A := A) (φ := ψ) ho hK hKO
    (by norm_num : (-(3/2) : ℝ) < 3/2) hψ hA hne hsupport n
  refine ⟨C, hC, fun p hp L hL => ?_⟩
  convert bound p hp L hL using 2
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (-(3/2) : ℝ) (3/2) := by simpa [uIcc_of_le (by norm_num : (-(3/2) : ℝ) ≤ 3/2)] using ht
  simp [ψ, squish_eq ht']

end QG.Scalar.Records.SmoothOutgoingHard
