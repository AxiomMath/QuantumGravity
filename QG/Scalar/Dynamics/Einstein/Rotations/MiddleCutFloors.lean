import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutReference
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows
import QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

/-! Agreement of the installed middle shells at the scheduled energy cuts. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Canonical.RadialDelay Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Each scheduled shell is above at least one of the two count-cut floors,
uniformly in the shell index at the middle energy and square-energy scales. -/
theorem middle_cut_floors {N j₀ : ℕ} {c : Constants} {W : Windows} {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ n,
      L^2 < idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1) ∨
      C/(1+(W.stage (L^5) : ℝ)) <
        (idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1) := by
  obtain ⟨A, hA, hRadius⟩ := idealColourCut_active_radius w
  let B := 1 + |C|
  have hB : 0 < B := by dsimp only [B]; positivity
  have hCB : C < B := (le_abs_self C).trans_lt (by dsimp only [B]; linarith)
  let δ := c.hbar^2 / ((24 : ℝ)^2*B)
  have hδ : 0 < δ := by dsimp only [δ]; positivity [c.quantum]
  have hLog : ∀ᶠ t : ℝ in atTop, scaleCost t^2 ≤ δ * t^(1/2 : ℝ) := by
    simpa only [mul_one] using scaleCost_pow_eventually_le one_pos (by norm_num : (0 : ℝ) < 1/2) hδ 2
  have hStageTop : Tendsto (fun L : ℝ => (W.stage (L^5) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4*A), hStageTop.eventually hLog]
    with L hL hLA hLog n
  by_cases hEnergy : L^2 < idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1)
  · exact Or.inl hEnergy
  · right
    let r := idealColourCutRadius w n
    let j := w.J n
    let ℓ := wickVertexDyadicStageLength j
    let t : ℝ := W.stage (L^5)
    have hr₀ : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w n)
    have hj : 1 ≤ j := (by norm_num : (1 : ℝ) ≤ 3).trans (w.stage n).1
    have hj₀ := zero_lt_one.trans_le hj
    have hℓ : 0 < ℓ := zero_lt_one.trans_le (idealColourCut_stage w n).1
    have hR := hRadius (sq_nonneg L) n (le_of_not_gt hEnergy)
    have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
    have hr : r ≤ L^5 := calc
      _ ≤ 1 + r := le_add_of_nonneg_left zero_le_one
      _ ≤ A * (1+L^2)^2 := hR
      _ ≤ A * (2*L^2)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hL₂]) 2) (zero_le_one.trans hA)
      _ = (4*A) * L^4 := by ring
      _ ≤ L * L^4 := mul_le_mul_of_nonneg_right hLA (by positivity)
      _ = L^5 := by ring
    have hjt : j ≤ t := by
      change w.J n ≤ (W.stage (L^5) : ℝ)
      rw [hw.index]
      exact Nat.cast_le.mpr (W.increasing hr)
    have ht : 1 ≤ t := hj.trans hjt
    have ht₀ := zero_lt_one.trans_le ht
    have hℓLog := Real.log_le_sub_one_of_pos (show 0 < 1+Real.log j by
      positivity [Real.log_nonneg hj])
    have hLogStage := Real.log_le_log hj₀ (show j ≤ 2+t by linarith only [hjt])
    have hLength : ℓ ≤ scaleCost t := by
      dsimp only [ℓ, wickVertexDyadicStageLength, scaleCost]
      linarith only [hℓLog, hLogStage]
    have hLengthSq : ℓ^2 ≤ δ * t^(1/2 : ℝ) :=
      (pow_le_pow_left₀ hℓ.le hLength 2).trans hLog
    have hStagePower : j^(1/8 : ℝ) ≤ t^(1/2 : ℝ) :=
      (Real.rpow_le_rpow hj₀.le hjt (by norm_num : (0 : ℝ) ≤ 1/8)).trans
        (Real.rpow_le_rpow_of_exponent_le ht (by norm_num))
    let d := j^(1/8 : ℝ) * (24*ℓ)^2
    have hd : 0 < d := by dsimp only [d]; positivity
    have hDenom : d ≤ (24 : ℝ)^2 * δ * t := calc
      _ = (24 : ℝ)^2 * (j^(1/8 : ℝ) * ℓ^2) := by dsimp only [d]; ring
      _ ≤ (24 : ℝ)^2 * (t^(1/2 : ℝ) * (δ * t^(1/2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hStagePower hLengthSq (sq_nonneg _) (by positivity)) (by norm_num)
      _ = (24 : ℝ)^2 * δ * (t^(1/2 : ℝ) * t^(1/2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add ht₀, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
    have hCompare : B/t ≤ c.hbar^2/d := by
      apply (div_le_div_iff₀ ht₀ hd).mpr
      calc
        B*d ≤ B*((24 : ℝ)^2*δ*t) := mul_le_mul_of_nonneg_left hDenom hB.le
        _ = c.hbar^2*t := by dsimp only [δ]; field_simp
    have hFloor := (wickVertexDyadic_countFloors (j := j) c.quantum.le hr₀ hℓ).2
    change C/(1+t) < _
    calc
      _ < B/(1+t) := div_lt_div_of_pos_right hCB (by positivity)
      _ ≤ B/t := div_le_div_of_nonneg_left hB.le ht₀ (le_add_of_nonneg_left zero_le_one)
      _ ≤ c.hbar^2/d := hCompare
      _ = c.hbar^2*j^(-1/8 : ℝ)/(24*ℓ)^2 := by
        dsimp only [d]
        rw [show (-1/8 : ℝ) = -(1/8 : ℝ) by ring, Real.rpow_neg hj₀.le,
          ← div_eq_mul_inv, div_div]
      _ ≤ _ := hFloor

/-- The two middle input projections annihilate the shell defect jointly
for every scheduled shell and every compression width. -/
theorem middle_shell_agrees {N j₀ : ℕ} {c : Constants} {W : Windows} {H : Hilbert}
    (P : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (w : SplittingWindows N c) (S : Sectors H) (hw : Scheduled W j₀ w) (C : ℝ)
    (hOne : ∀ n a : ℕ, (a : ℝ) < idealColourCutCount w n → w.F n a = 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℝ) (n : ℕ) (U V : Op H),
      IdealColourCutRow P R ρ w S d n (w.cap n) (w.F n) U →
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) V →
      ∀ v : H.E, (S.fock c.hbar).energy.P (Iic (L^2)) v = v →
      ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio (C/(1+(W.stage (L^5) : ℝ)))) v = v →
      idealColourCutShell w S n U v = idealColourCutShell w S n V v := by
  filter_upwards [middle_cut_floors hw C] with L hFloor d n U V hU hV v hE hSq
  let Δ := idealColourCutShell w S n U - idealColourCutShell w S n V
  obtain ⟨hZE, hZSq⟩ := idealColourCut_shell_floors P R ρ w S hOne d n U V hU hV
  apply sub_eq_zero.mp (show Δ v = 0 from ?_)
  rcases hFloor n with h | h
  · have hz := wickVertexDyadic_zero_energy_window (S.fock c.hbar).energy Δ h hZE
    have hEval := congrArg (fun D : Op H => D v) hz
    change Δ ((S.fock c.hbar).energy.P (Iic (L^2)) v) = 0 at hEval
    rwa [hE] at hEval
  · let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let Q := Sq.P (Iio (C/(1+(W.stage (L^5) : ℝ))))
    let J := Sq.P (Iio ((idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1)))
    have hQ : J.comp Q = Q := by
      change J * Q = Q
      rw [← Sq.inter _ _ measurableSet_Iio measurableSet_Iio,
        inter_eq_right.mpr (Iio_subset_Iio h.le)]
    have hz : Δ.comp Q = 0 := by
      rw [← hQ, ← ContinuousLinearMap.comp_assoc, hZSq, ContinuousLinearMap.zero_comp]
    have hEval := congrArg (fun D : Op H => D v) hz
    change Δ (Q v) = 0 at hEval
    rwa [hSq] at hEval

end QG.Scalar.Dynamics.Einstein
