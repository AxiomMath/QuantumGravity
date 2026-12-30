import QG.Scalar.Measurements.Area.LowBlock.Bands

/-! The fixed windowed weight for the scaled pair integral. -/

noncomputable section

open QG.ScalarModel

namespace QG.Scalar.Measurements.Area.LowBlock

def pairWeight (k d : Space3) : ℝ :=
  firstWindow d * secondWindow (-k-d) /
    (Real.sqrt (‖d‖ * ‖-k-d‖) * (‖d‖ + ‖-k-d‖ + ‖k‖))

theorem pairWeight_nonneg (k d : Space3) : 0 ≤ pairWeight k d := by
  unfold pairWeight firstWindow secondWindow
  exact div_nonneg (mul_nonneg (radialWindow_nonneg _) (radialWindow_nonneg _)) (by positivity)

theorem pairWeight_pos_of_windows {k d : Space3}
    (hd : 0 < firstWindow d) (hs : 0 < secondWindow (-k-d)) : 0 < pairWeight k d := by
  have h₁ := (firstWindow_ring hd.ne').1
  have h₂ := (secondWindow_ring hs.ne').1
  have h₃ : 0 < ‖d‖ := by linarith
  have h₄ : 0 < ‖-k-d‖ := by linarith
  exact div_pos (mul_pos hd hs) (by positivity)

theorem bandCore_of_pairWeight_ne_zero {k d : Space3} (h : pairWeight k d ≠ 0) :
    bandCore 1 k ∧ bandCore 1 d := by
  have hd : firstWindow d ≠ 0 := fun hh => h (by simp [pairWeight,hh])
  have hs : secondWindow (-k-d) ≠ 0 := fun hh => h (by simp [pairWeight,hh])
  obtain ⟨hk₁,hk₂⟩ := windows_output_ring hd hs
  rw [show -d-(-k-d) = k by abel] at hk₁ hk₂
  obtain ⟨hd₁,hd₂⟩ := firstWindow_ring hd
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem pairWeight_eq_zero_of_not_bandCore_left {k d : Space3} (h : ¬ bandCore 1 k) :
    pairWeight k d = 0 :=
  not_ne_iff.mp (fun h' => h (bandCore_of_pairWeight_ne_zero h').1)

theorem pairWeight_eq_zero_of_not_bandCore_right {k d : Space3} (h : ¬ bandCore 1 d) :
    pairWeight k d = 0 :=
  not_ne_iff.mp (fun h' => h (bandCore_of_pairWeight_ne_zero h').2)

private theorem pairWeight_clipped (k d : Space3) :
    pairWeight k d = firstWindow d * secondWindow (-k-d) /
      (Real.sqrt (max (1/4 : ℝ) ‖d‖ * max (1/4 : ℝ) ‖-k-d‖) *
        (max (1/4 : ℝ) ‖d‖ + max (1/4 : ℝ) ‖-k-d‖ + ‖k‖)) := by
  by_cases hd : firstWindow d = 0
  · simp [pairWeight,hd]
  by_cases hs : secondWindow (-k-d) = 0
  · simp [pairWeight,hs]
  have h₁ := (firstWindow_ring hd).1
  have h₂ := (secondWindow_ring hs).1
  rw [pairWeight,max_eq_right (by linarith : (1/4 : ℝ) ≤ ‖d‖),
    max_eq_right (by linarith : (1/4 : ℝ) ≤ ‖-k-d‖)]

theorem pairWeight_continuous : Continuous (fun p : Space3 × Space3 => pairWeight p.1 p.2) := by
  simp only [pairWeight_clipped]
  apply Continuous.div
  · unfold firstWindow secondWindow
    have hWindow := (radialWindow_contDiff (n := 0)).continuous
    exact (hWindow.comp (by fun_prop)).mul (hWindow.comp (by fun_prop))
  · fun_prop
  · intro p
    have hm (x : Space3) : 0 < max (1/4 : ℝ) ‖x‖ :=
      (by norm_num : (0 : ℝ) < 1/4).trans_le (le_max_left _ _)
    exact (mul_pos (Real.sqrt_pos.mpr (mul_pos (hm _) (hm _))) (by positivity)).ne'

theorem pairWeight_isometry (J : Space3 ≃ₗᵢ[ℝ] Space3) (k d : Space3) :
    pairWeight (J k) (J d) = pairWeight k d := by
  rw [pairWeight,pairWeight,show -J k-J d = J (-k-d) by simp]
  simp only [firstWindow,secondWindow,J.norm_map]

end QG.Scalar.Measurements.Area.LowBlock
