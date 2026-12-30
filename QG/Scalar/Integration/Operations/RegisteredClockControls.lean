import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFade

/-! Smooth speed and security controls for the original clock schedule. -/

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Integration

open QG.Scalar.Barriers (apertureStep apertureStep_spec)

private theorem apertureStep_band (a b t : ℝ) :
    apertureStep a b t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The speed equals the unmodified velocity on the inner interval. -/
def registeredClockSpeed (t : ℝ) : ℝ :=
  t * apertureStep (-2) (-1) t * (1 - apertureStep 1 2 t)

theorem registeredClockSpeed_spec :
    HasCompactSupport registeredClockSpeed ∧
    (∀ n : ℕ, ContDiff ℝ n registeredClockSpeed) ∧
    ∀ t, |t| ≤ 1 → registeredClockSpeed t = t := by
  have hL := apertureStep_spec (by norm_num : (-2 : ℝ) < -1)
  have hR := apertureStep_spec (by norm_num : (1 : ℝ) < 2)
  refine ⟨(isCompact_Icc (a := (-2 : ℝ)) (b := 2)).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ isClosed_Icc), ?_, ?_⟩
  · intro t ht
    change registeredClockSpeed t ≠ 0 at ht
    constructor
    · by_contra! h
      exact ht (by simp [registeredClockSpeed, hL.2.2.2.1 t h.le])
    · by_contra! h
      exact ht (by simp [registeredClockSpeed, hR.2.2.2.2 t h.le])
  · intro n
    exact (contDiff_id.mul (hL.2.1 n)).mul (contDiff_const.sub (hR.2.1 n))
  · intro t ht
    obtain ⟨h₁, h₂⟩ := abs_le.mp ht
    simp [registeredClockSpeed, hL.2.2.2.2 t h₁, hR.2.2.2.1 t h₂]

private def clockClipLower (t : ℝ) : ℝ :=
  1 / 3 + apertureStep (1 / 3) (5 / 12) t * (t - 1 / 3)

/-- Two smooth transitions enforce the security interval and keep the
literal input on the full operating interval. -/
def registeredClockClip (t : ℝ) : ℝ :=
  clockClipLower t + apertureStep (9 / 4) 3 t * (3 - clockClipLower t)

theorem registeredClockClip_spec :
    (∀ n : ℕ, ContDiff ℝ n registeredClockClip) ∧
    (∀ t, registeredClockClip t ∈ Icc (1 / 3 : ℝ) 3) ∧
    ∀ t ∈ Icc (5 / 12 : ℝ) (9 / 4), registeredClockClip t = t := by
  have hL := apertureStep_spec (by norm_num : (1 / 3 : ℝ) < 5 / 12)
  have hR := apertureStep_spec (by norm_num : (9 / 4 : ℝ) < 3)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hLower : ContDiff ℝ n clockClipLower :=
      contDiff_const.add ((hL.2.1 n).mul (contDiff_id.sub contDiff_const))
    exact hLower.add ((hR.2.1 n).mul (contDiff_const.sub hLower))
  · intro t
    by_cases hl : t ≤ 1 / 3
    · have he : registeredClockClip t = 1 / 3 := by
        rw [registeredClockClip, hR.2.2.2.1 t (by linarith), zero_mul, add_zero,
          clockClipLower, hL.2.2.2.1 t hl, zero_mul, add_zero]
      rw [he]
      norm_num
    by_cases hh : 3 ≤ t
    · have he : registeredClockClip t = 3 := by
        simp [registeredClockClip, hR.2.2.2.2 t hh]
      rw [he]
      norm_num
    have hlow := apertureStep_band (1 / 3) (5 / 12) t
    have hupp := apertureStep_band (9 / 4) 3 t
    have hdiff : 0 ≤ t - 1 / 3 := sub_nonneg.mpr (le_of_not_ge hl)
    have h₁ : 1 / 3 ≤ clockClipLower t := by
      unfold clockClipLower
      linarith [mul_nonneg hlow.1 hdiff]
    have h₂ : clockClipLower t ≤ 3 := by
      unfold clockClipLower
      linarith [mul_le_of_le_one_left hdiff hlow.2]
    unfold registeredClockClip
    exact ⟨h₁.trans (le_add_of_nonneg_right (mul_nonneg hupp.1 (sub_nonneg.mpr h₂))),
      by linarith [mul_le_of_le_one_left (sub_nonneg.mpr h₂) hupp.2]⟩
  · intro t ht
    simp only [registeredClockClip, hR.2.2.2.1 t ht.2, zero_mul, add_zero, clockClipLower,
      hL.2.2.2.2 t ht.1, one_mul]
    ring

end QG.Scalar.Integration
