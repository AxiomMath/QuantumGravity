import QG.Scalar.Geometry.Flow.CutStability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A scalar Grönwall estimate for signed Volterra integrals. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Geometry.Dirichlet

private theorem volterra_bound_forward {f : ℝ → ℝ} {T A C t : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hn : ∀ s ∈ Ioo (-T) T, 0 ≤ f s) (hc : ContinuousOn f (Ioo (-T) T))
    (hb : ∀ s ∈ Ico (0:ℝ) T, f s ≤ A + C * ∫ u in (0:ℝ)..s, f u)
    (ht : 0 ≤ t) (ht' : t < T) :
    f t ≤ A * Real.exp (C * t) := by
  let g (s : ℝ) := A + C * ∫ u in (0:ℝ)..s, f u
  have hT : 0 < T := ht.trans_lt ht'
  have hI {s : ℝ} (hs : s ∈ Icc (0:ℝ) t) : Icc 0 s ⊆ Ioo (-T) T :=
    fun u hu => ⟨(neg_lt_zero.mpr hT).trans_le hu.1, (hu.2.trans hs.2).trans_lt ht'⟩
  have hD (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : HasDerivAt g (C * f s) s := by
    have hca := (hc s (hI hs ⟨hs.1, le_rfl⟩)).continuousAt
      (isOpen_Ioo.mem_nhds (hI hs ⟨hs.1, le_rfl⟩))
    have hfi : IntervalIntegrable f volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs.1]
      exact hc.mono (hI hs)
    have hFTC := intervalIntegral.integral_hasDerivAt_right hfi
      (hc.stronglyMeasurableAtFilter isOpen_Ioo s (hI hs ⟨hs.1, le_rfl⟩)) hca
    exact (hFTC.const_mul C).const_add A
  have hg (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : 0 ≤ g s :=
    add_nonneg hA (mul_nonneg hC (intervalIntegral.integral_nonneg (μ := volume) hs.1
      (fun u hu => hn u (hI hs hu))))
  have heq : ‖g 0‖ = A := by simp [g, Real.norm_eq_abs, abs_of_nonneg hA]
  have hx := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0) (K := C)
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hD s (Ico_subset_Icc_self hs)).hasDerivWithinAt) heq.le
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      simp only [add_zero, Real.norm_eq_abs, abs_of_nonneg (hg s hs'),
        abs_of_nonneg (mul_nonneg hC (hn s (hI hs' ⟨hs.1, le_rfl⟩)))]
      exact mul_le_mul_of_nonneg_left (hb s ⟨hs.1, hs.2.trans ht'⟩) hC)
    t ⟨ht, le_rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hg t ⟨ht, le_rfl⟩), gronwallBound_ε0, sub_zero] at hx
  exact (hb t ⟨ht, ht'⟩).trans hx

theorem volterra_bound_signed {f : ℝ → ℝ} {T A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hn : ∀ s ∈ Ioo (-T) T, 0 ≤ f s) (hc : ContinuousOn f (Ioo (-T) T))
    (hb : ∀ s ∈ Ioo (-T) T, f s ≤ A + C * |∫ u in (0:ℝ)..s, f u|)
    {t : ℝ} (ht : |t| < T) :
    f t ≤ A * Real.exp (C * |t|) := by
  by_cases h : 0 ≤ t
  · rw [abs_of_nonneg h] at ht ⊢
    apply volterra_bound_forward hA hC hn hc _ h ht
    intro s hs
    have hS : Icc (0 : ℝ) s ⊆ Ioo (-T) T := fun u hu =>
      ⟨by linarith [hu.1, hs.1, hs.2], hu.2.trans_lt hs.2⟩
    have hI := intervalIntegral.integral_nonneg (μ := volume) hs.1 fun u hu => hn u (hS hu)
    simpa only [abs_of_nonneg hI] using hb s (hS ⟨hs.1, le_rfl⟩)
  · let g (s : ℝ) := f (-s)
    have hmaps : MapsTo (fun s : ℝ => -s) (Ioo (-T) T) (Ioo (-T) T) := by
      intro s hs
      exact abs_lt.mp (by rw [abs_neg]; exact abs_lt.mpr hs)
    have hn' : ∀ s ∈ Ioo (-T) T, 0 ≤ g s := fun s hs => hn (-s) (hmaps hs)
    have hc' : ContinuousOn g (Ioo (-T) T) :=
      hc.comp continuous_id.neg.continuousOn hmaps
    have hb' (s : ℝ) (hs : s ∈ Ico (0:ℝ) T) : g s ≤ A + C * ∫ u in (0:ℝ)..s, g u := by
      have hS : Icc (0 : ℝ) s ⊆ Ioo (-T) T := fun u hu =>
        ⟨by linarith [hu.1, hs.1, hs.2], hu.2.trans_lt hs.2⟩
      have hI := intervalIntegral.integral_nonneg (μ := volume) hs.1 fun u hu => hn' u (hS hu)
      have he : (∫ u in (0:ℝ)..s, g u) = -(∫ u in (0:ℝ)..-s, f u) := by
        change (∫ u in (0:ℝ)..s, f (-u)) = _
        rw [intervalIntegral.integral_comp_neg, neg_zero]
        exact intervalIntegral.integral_symm (f := f) (μ := volume) 0 (-s)
      have hnI : (∫ u in (0:ℝ)..-s, f u) ≤ 0 := by linarith only [he, hI]
      rw [he]
      simpa only [g, abs_of_nonpos hnI] using hb (-s) (hmaps (hS ⟨hs.1, le_rfl⟩))
    rw [abs_of_nonpos (le_of_not_ge h)] at ht ⊢
    simpa only [g, neg_neg] using volterra_bound_forward hA hC hn' hc' hb'
      (neg_nonneg.mpr (le_of_not_ge h)) ht

end QG.Scalar.Geometry.Dirichlet
