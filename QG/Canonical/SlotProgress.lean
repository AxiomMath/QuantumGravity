import QG.ScalarModel.LabDrive

/-! The normalized rate of one laboratory slot and its bounded action. -/

noncomputable section
open MeasureTheory

namespace QG.Canonical.Timing
open QG.ScalarModel

def progress (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (-1 : ℝ)..t, f s

variable {S : ℝ} {a : ℝ × ℝ} {f : ℝ → ℝ} {t : ℝ}

theorem progress_mono (hf : Lab.slotRate S a f) :
    MonotoneOn (progress f) (Set.Icc (-1 : ℝ) 4) := by
  intro u hu v _ huv
  exact intervalIntegral.integral_mono_interval le_rfl hu.1 huv
    (Filter.Eventually.of_forall hf.2.1) ((hf.1 0).continuous.intervalIntegrable (-1) v)

theorem progress_mem (hf : Lab.slotRate S a f) (ht : t ∈ Set.Icc (-1 : ℝ) 4) :
    progress f t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall ht.1 hf.2.1, ?_⟩
  have h4 : (4 : ℝ) ∈ Set.Icc (-1 : ℝ) 4 := by norm_num
  exact (progress_mono hf ht h4 ht.2).trans_eq hf.2.2.2

private theorem rate_zero (hf : Lab.slotRate S a f) {u : ℝ}
    (hu : ¬ |S * u - a.1| < a.2 / 2) : f u = 0 := by
  by_contra h
  exact hu (hf.2.2.1 (subset_tsupport f h))

private theorem integral_vanish {g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : ∀ s ∈ Set.Icc u v, g s = 0) : (∫ s in u..v, g s) = 0 := by
  calc
    _ = ∫ s in u..v, (0 : ℝ) := intervalIntegral.integral_congr (by
      rw [Set.uIcc_of_le huv]
      exact hg)
    _ = 0 := intervalIntegral.integral_zero

theorem progress_before (hS : 0 < S) (hf : Lab.slotRate S a f)
    (ht : t ∈ Set.Icc (-1 : ℝ) 4) (hBefore : S * t ≤ a.1 - a.2 / 2) :
    progress f t = 0 := by
  apply integral_vanish ht.1
  intro u hu
  apply rate_zero hf
  intro h
  have huS := mul_le_mul_of_nonneg_left hu.2 hS.le
  have hLow := (abs_lt.mp h).1
  linarith

theorem progress_after (hS : 0 < S) (hf : Lab.slotRate S a f)
    (ht : t ∈ Set.Icc (-1 : ℝ) 4) (hAfter : a.1 + a.2 / 2 ≤ S * t) :
    progress f t = 1 := by
  have hTail : (∫ u in t..4, f u) = 0 := by
    apply integral_vanish ht.2
    intro u hu
    apply rate_zero hf
    intro h
    have huS := mul_le_mul_of_nonneg_left hu.1 hS.le
    have hHigh := (abs_lt.mp h).2
    linarith
  have hCont := (hf.1 0).continuous
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (μ := volume) (-1) t) (hCont.intervalIntegrable t 4)
  rw [hTail, add_zero, hf.2.2.2] at hSplit
  exact hSplit

def actionAt {H : Hilbert} (f : ℝ → ℝ) (K : Op H) (enabled : Bool) (t : ℝ) : Op H :=
  NormedSpace.exp ((-Complex.I * ((if enabled then progress f t else 0 : ℝ) : ℂ)) • K)

theorem actionAt_disabled {H : Hilbert} (K : Op H) : actionAt f K false t = 1 := by
  simp [actionAt]

theorem actionAt_before {H : Hilbert} (K : Op H) (hS : 0 < S) (hf : Lab.slotRate S a f)
    (ht : t ∈ Set.Icc (-1 : ℝ) 4) (hBefore : S * t ≤ a.1 - a.2 / 2) :
    actionAt f K true t = 1 := by
  simp [actionAt, progress_before hS hf ht hBefore]

theorem actionAt_after {H : Hilbert} (K : Op H) (hS : 0 < S) (hf : Lab.slotRate S a f)
    (ht : t ∈ Set.Icc (-1 : ℝ) 4) (hAfter : a.1 + a.2 / 2 ≤ S * t) :
    actionAt f K true t = NormedSpace.exp ((-Complex.I) • K) := by
  simp [actionAt, progress_after hS hf ht hAfter]

end QG.Canonical.Timing
