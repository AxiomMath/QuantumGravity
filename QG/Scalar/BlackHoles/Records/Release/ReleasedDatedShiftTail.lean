import QG.Scalar.BlackHoles.Records.Release.ReleasedExteriorDating

/-! Bounds for the recovered-shift tag on the same dated whole-line
profiles, before replacing them by the physical occupied load. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding HighClock LineFibre bandProject blockVector
open QG.Canonical.BH QG.Canonical.BH.Driven QG.ScalarModel.BH.Driven
open QG.Canonical.IncidentCalibration
open scoped Classical ComplexConjugate ENNReal SchwartzMap

namespace QG.Scalar.Records

open private lineFibre_right_position releaseRecoveredTail_measurable releaseClockPosition_measurable
  from QG.Scalar.BlackHoles.Records.Release.ReleasedShiftTail
open private clockBandProject spectrumProject from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

private theorem release_lineFibre_norm_sq (clock : HighClock x f J) (j : ℕ)
    {v : (clock.H j).E} {g : ℝ → x.H.E} (hg : LineFibre clock j v g) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖g q‖ ^ 2) := by
  obtain ⟨U, hU⟩ := exists_releaseLineUnitary clock j
  rw [← U.norm_map v, (hU v g hg.1).mp hg, ofReal_norm_sq_L2]
  apply lintegral_congr_ae
  filter_upwards [hg.1.coeFn_toLp] with q hq
  rw [hq]

private theorem release_carrier_phase_norm (t : ℝ) (u : x.H.E) :
    ‖B.clock.data.C.bounded (forward 1 t) u‖ = ‖u‖ := by
  have hUnit : star (forward 1 t) * forward 1 t = 1 := by
    funext p
    simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.conj_mul', Pi.one_apply,
      forwardWave, waveNorm, one_pow, Complex.ofReal_one]
  exact (QG.Spectral.unitaryPhase _ (forwardBB 1 t) hUnit).norm_map u

private theorem release_cubic_gap {R : ℝ} (hR : 4 ≤ R) {j : ℕ} (hj : active R j) :
    R ≤ clockSpeed B.clock.s j * R ^ 3 := by
  let s := B.clock.s
  have hR₀ : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 4).trans hR
  have hGain : 0 < gain s j := by unfold gain r; positivity
  have hG : gain s j ≤ r j := by
    unfold gain
    conv_rhs => rw [← Real.rpow_one (r j)]
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    have hm : (0 : ℝ) ≤ (s.m j : ℝ) := Nat.cast_nonneg _
    exact (div_le_one (by positivity)).2 (by linarith)
  have hProd :
      R * gain s j ≤ R ^ 3 := calc
    _ ≤ R * r j := mul_le_mul_of_nonneg_left hG hR₀
    _ ≤ R * (4 * R) := mul_le_mul_of_nonneg_left hj.2 hR₀
    _ ≤ R ^ 3 := by
      have hh := mul_le_mul_of_nonneg_right hR (sq_nonneg R)
      linarith only [hh]
  rw [clockSpeed, inv_mul_eq_div]
  exact (le_div_iff₀ hGain).mpr hProd

private theorem release_separated_position_mass_le (H : Hilbert) (g : 𝓢(ℝ, H.E))
    {S : Set ℝ} (hS : MeasurableSet S) (center b : ℝ) (hb : 0 < b)
    (hGap : ∀ q ∈ S, b ≤ |q - center|) (n : ℕ) :
    (∫⁻ q in S, ENNReal.ofReal (‖g (q - center)‖ ^ 2)) ≤
      ENNReal.ofReal ((b ^ (2 * n))⁻¹) *
        ∫⁻ q, ENNReal.ofReal (|q| ^ (2 * n) * ‖g q‖ ^ 2) := by
  let W (q : ℝ) := ENNReal.ofReal (|q| ^ (2 * n) * ‖g q‖ ^ 2)
  have hW : Measurable W := by dsimp only [W]; fun_prop
  have hPres : MeasurePreserving (fun q : ℝ => q - center) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-center)
  rw [← hPres.lintegral_comp hW, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hS]
  apply lintegral_mono
  intro q
  by_cases hq : q ∈ S
  · rw [indicator_of_mem hq]
    dsimp only [W]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (pow_pos hb _)).mpr
    rw [mul_comm (‖g (q - center)‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (hGap q hq) _) (sq_nonneg _)
  · rw [indicator_of_notMem hq]
    exact zero_le

/-- At the original load date the recovered shift is centered at the
same delay as the activation profile. A cubic tail has native position
gap at least the radius on active dyads. -/
theorem release_datedProfile_shiftTail_le {R : ℝ} (hR : 4 ≤ R)
    {j : ℕ} (hj : active R j) (d : ℝ) (g : 𝓢(ℝ, x.H.E)) (v : (B.clock.H j).E)
    (hBand : (B.clock.join j).left.pull (bandProject B.clock.data j) v = v)
    (hFibre : LineFibre B.clock j v
      (fun q => g (q - clockSpeed B.clock.s j * (startTime B R - d)))) (n : ℕ) :
    let t := loadTime R - startTime B R
    ENNReal.ofReal (‖releaseClockDetection B j (loadTime R) (releaseRecoveredTail d (R ^ 3))
      (releaseAdvance B j t v)‖ ^ 2) ≤
        ENNReal.ofReal ((R ^ (2 * n))⁻¹) *
          ∫⁻ q, ENNReal.ofReal (|q| ^ (2 * n) * ‖g q‖ ^ 2) := by
  intro t
  let L := loadTime R
  let speed := clockSpeed B.clock.s j
  let center := speed * (L - d)
  let S := releaseClockPosition B j L (releaseRecoveredTail d (R ^ 3))
  have hS : MeasurableSet S := releaseClockPosition_measurable j L
    (releaseRecoveredTail_measurable d (R ^ 3))
  have hs : 0 < speed := (release_clockSpeed_bounds B j).1
  have hPositive : 0 < R := (by norm_num : (0 : ℝ) < 4).trans_le hR
  have hGap (q : ℝ) (hq : q ∈ S) : R ≤ |q - center| := by
    have hTail : R ^ 3 < |L - q / speed - d| := hq.2
    have he : q - center = -speed * (L - q / speed - d) := by
      dsimp only [center]
      field_simp [hs.ne']
      ring
    rw [he, abs_mul, abs_neg, abs_of_pos hs]
    exact (release_cubic_gap B hR hj).trans (mul_le_mul_of_nonneg_left hTail.le hs.le)
  let y (q : ℝ) := B.clock.data.C.bounded (forward 1 t)
    (g (q - speed * t - speed * (startTime B R - d)))
  have hy : LineFibre B.clock j (releaseAdvance B j t v) y :=
    releaseAdvance_lineFibre B j t hFibre
  have hBand' := releaseAdvance_preserves_regular_band B j t v hBand
  have hDetect : LineFibre B.clock j
      (releaseClockDetection B j L (releaseRecoveredTail d (R ^ 3)) (releaseAdvance B j t v))
      (S.indicator y) := by
    unfold releaseClockDetection
    rw [mul_apply_eq_comp]
    change LineFibre B.clock j
      ((B.clock.join j).right.pull (B.clock.line.X.P S)
        ((B.clock.join j).left.pull (bandProject B.clock.data j) (releaseAdvance B j t v))) _
    rw [hBand']
    exact lineFibre_right_position j hy hS
  refine (release_lineFibre_norm_sq B.clock j hDetect).trans_le ?_
  have hEq : (fun q => ENNReal.ofReal (‖S.indicator y q‖ ^ 2)) =
      S.indicator (fun q => ENNReal.ofReal (‖g (q - center)‖ ^ 2)) := by
    funext q
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq, indicator_of_mem hq]
      dsimp only [y]
      rw [release_carrier_phase_norm]
      congr 4
      dsimp only [t, center, L]
      ring
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, norm_zero]
      norm_num
  rw [hEq, lintegral_indicator hS]
  exact release_separated_position_mass_le x.H g hS center R hPositive hGap n


private theorem releaseClockDetection_norm_le (j : ℕ) (t : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ‖releaseClockDetection B j t S‖ ≤ 1 := by
  let W := B.clock.join j
  let P := B.clock.line.X.P (releaseClockPosition B j t S)
  let E := bandProject B.clock.data j
  have hP := spectrumProject B.clock.line.X (releaseClockPosition_measurable (B := B) j t hS)
  have hE := clockBandProject B.clock.data j
  have hPn := (show IsStarProjection P from ⟨hP.2, hP.1⟩).norm_le
  have hEn := (show IsStarProjection E from ⟨hE.2, hE.1⟩).norm_le
  have hp := (QG.Witness.pullNorm W.right.toOperation P).trans hPn
  have he := (QG.Witness.pullNorm W.left.toOperation E).trans hEn
  change ‖W.right.pull P * W.left.pull E‖ ≤ 1
  exact (norm_mul_le _ _).trans (by
    simpa only [one_mul] using (mul_le_mul hp he (norm_nonneg _) zero_le_one))

private theorem releaseClockDetection_sq_le_comparison (j : ℕ) (t : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (u v : (B.clock.H j).E) :
    ENNReal.ofReal (‖releaseClockDetection B j t S u‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖u - v‖ ^ 2) + 2 * ENNReal.ofReal (‖releaseClockDetection B j t S v‖ ^ 2) := by
  let P := releaseClockDetection B j t S
  have hDif : ‖P (u - v)‖ ≤ ‖u - v‖ := by
    simpa only [one_mul] using P.le_of_opNorm_le (releaseClockDetection_norm_le B j t hS) (u - v)
  have hb : ‖P u‖ ≤ ‖u - v‖ + ‖P v‖ := by
    calc
      _ = ‖P (u - v) + P v‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hDif le_rfl)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hSq : ‖P u‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖P v‖ ^ 2 := by
    nlinarith only [hh, sq_nonneg (‖u - v‖ - ‖P v‖)]
  change ENNReal.ofReal (‖P u‖ ^ 2) ≤ 2 * ENNReal.ofReal (‖u - v‖ ^ 2) +
    2 * ENNReal.ofReal (‖P v‖ ^ 2)
  refine (ENNReal.ofReal_le_ofReal hSq).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  norm_num

private abbrev ShiftDyad := {j : ℕ // B.clock.s.floor ≤ j}

/-- The cubic recovered-shift sum on the actual occupied input follows
from fixed seminorms at activation and rapid squared approximation at
load. The inactive load error is included in the same sum. -/
theorem arrival_releaseShiftTail_cubic_eventually_of_letter_profiles
    (A : Occupation B) (i : Bool) (anchor : ℝ → ℝ)
    (hProfile : ∀ (S : Finset (ℕ × ℕ)) (N : ℕ), ∀ᶠ R : ℝ in atTop,
      ∀ h : A.first ≤ R, ∀ k : Fin 3,
        ∃ (g : ShiftDyad B → 𝓢(ℝ, x.H.E)) (v : ∀ j : ShiftDyad B, (B.clock.H j).E),
          (∀ j : ShiftDyad B, (B.clock.join j).left.pull (bandProject B.clock.data j) (v j) = v j) ∧
          (∀ j : ShiftDyad B, ¬active R j → v j = 0) ∧
          (∀ j : ShiftDyad B, active R j → LineFibre B.clock j (v j)
            (fun q => g j (q - clockSpeed B.clock.s j * (startTime B R - anchor R)))) ∧
          (∑' j, ENNReal.ofReal (((S.sup (schwartzSeminormFamily ℂ ℝ x.H.E)) (g j)) ^ 2)) ≤
            ENNReal.ofReal (Real.sqrt R) ∧
          (∑' j : ShiftDyad B, ENNReal.ofReal
            (‖blockVector B.clock j (arrival A i R h (ket k)) -
            releaseAdvance B j (loadTime R - startTime B R) (v j)‖ ^ 2)) ≤
              ENNReal.ofReal ((R ^ N)⁻¹)) :
    ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      (∑' j : ShiftDyad B, ENNReal.ofReal
        (‖releaseClockDetection B j (loadTime R) (releaseRecoveredTail (anchor R) (R ^ 3))
          (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)) ≤ ENNReal.ofReal ((R ^ m)⁻¹) := by
  intro m
  let n := m + 1
  obtain ⟨S, C, hC, hMoment⟩ := release_positionMoment_le_seminorm x.H n
  filter_upwards [eventually_ge_atTop (max 4 (C ^ 2)), hProfile S n] with R hR hData
  intro h k
  obtain ⟨g, v, hBand, hInactive, hFibre, hBudget, hNear⟩ := hData h k
  have hFour : 4 ≤ R := (le_max_left _ _).trans hR
  have hOne : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 4).trans hFour
  have hPos : 0 < R := zero_lt_one.trans_le hOne
  have hC' : C ≤ Real.sqrt R := (Real.le_sqrt hC hPos.le).mpr ((le_max_right _ _).trans hR)
  let t := loadTime R
  let event := releaseRecoveredTail (anchor R) (R ^ 3)
  let V (j : ShiftDyad B) := releaseAdvance B j (t - startTime B R) (v j)
  let U (j : ShiftDyad B) := blockVector B.clock j (arrival A i R h (ket k))
  let P (j : ShiftDyad B) := releaseClockDetection B j t event
  let M (j : ShiftDyad B) := ENNReal.ofReal
    (((S.sup (schwartzSeminormFamily ℂ ℝ x.H.E)) (g j)) ^ 2)
  let K := ENNReal.ofReal ((R ^ (2 * n))⁻¹)
  let ε := ENNReal.ofReal ((R ^ n)⁻¹)
  have hMomentSum : (∑' j : ShiftDyad B, ENNReal.ofReal (‖P j (V j)‖ ^ 2)) ≤ ε := by
    calc
      _ ≤ ∑' j : ShiftDyad B, K * (ENNReal.ofReal C * M j) := by
        apply ENNReal.tsum_le_tsum
        intro j
        by_cases hj : active R (j : ℕ)
        · refine (release_datedProfile_shiftTail_le B hFour hj (anchor R) (g j) (v j)
              (hBand j) (hFibre j hj) n).trans ?_
          rw [← ENNReal.ofReal_mul hC]
          gcongr
          exact hMoment (g j)
        · simp only [P, V, hInactive j hj, map_zero, norm_zero]
          norm_num
      _ = K * (ENNReal.ofReal C * ∑' j, M j) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ K * (ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt R)) := by gcongr
      _ ≤ K * ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_mul hC]
        gcongr
        exact (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)).trans_eq
          (by rw [← pow_two, Real.sq_sqrt hPos.le])
      _ ≤ ε := by
        dsimp only [ε]
        rw [← ENNReal.ofReal_mul (by dsimp [n]; positivity), inv_mul_eq_div, ← one_div]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_div_iff₀ (pow_pos hPos _) (pow_pos hPos _), one_mul, ← pow_succ']
        apply pow_le_pow_right₀ hOne
        dsimp [n]
        omega
  calc
    _ ≤ ∑' j : ShiftDyad B, (2 * ENNReal.ofReal (‖U j - V j‖ ^ 2) +
        2 * ENNReal.ofReal (‖P j (V j)‖ ^ 2)) := ENNReal.tsum_le_tsum fun j =>
      releaseClockDetection_sq_le_comparison B j t (releaseRecoveredTail_measurable _ _) (U j) (V j)
    _ = 2 * (∑' j, ENNReal.ofReal (‖U j - V j‖ ^ 2)) +
        2 * (∑' j, ENNReal.ofReal (‖P j (V j)‖ ^ 2)) := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ 2 * ε + 2 * ε := by gcongr
    _ ≤ _ := by
      have hC : (4 : ℝ) * (R ^ n)⁻¹ ≤ (R ^ m)⁻¹ := by
        dsimp only [n]
        rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (4 : ℝ), mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (by simpa only [mul_inv_cancel₀ hPos.ne'] using
            mul_le_mul_of_nonneg_right hFour (inv_nonneg.mpr hPos.le))
          (by positivity)).trans_eq (mul_one _)
      change 2 * ENNReal.ofReal ((R ^ n)⁻¹) + 2 * ENNReal.ofReal ((R ^ n)⁻¹) ≤ _
      rw [← add_mul, show (2 : ℝ≥0∞) + 2 = 4 by norm_num, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hC


/-- The three occupied letter tail estimates control the original shift
tag uniformly on the admitted incident unit ball. -/
theorem arrival_releaseShiftTag_cubic_eventually_of_letter_bounds
    (I : Inputs B) (cal : OnInputs I) (A : Occupation B) (i : Bool) (anchor : ℝ → ℝ)
    (hLetter : ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      (∑' j : ShiftDyad B, ENNReal.ofReal
        (‖releaseClockDetection B j (loadTime R) (releaseRecoveredTail (anchor R) (R ^ 3))
          (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)) ≤ ENNReal.ofReal ((R ^ m)⁻¹)) :
    ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ z : Letters.E, ‖z‖ ≤ 1 →
      B.Y.μ (loadTime R) (arrival A i R h z)
          (releaseShiftEvent (releaseRecoveredTail (anchor R) (R ^ 3))) ≤
        ENNReal.ofReal ((R ^ m)⁻¹) := by
  intro m
  filter_upwards [eventually_ge_atTop (3 : ℝ), hLetter (m + 1)] with R hR hL
  intro h z hz
  let t := loadTime R
  let E := releaseRecoveredTail (anchor R) (R ^ 3)
  let P (j : ShiftDyad B) := releaseClockDetection B j t E
  let w (k : Fin 3) (j : ShiftDyad B) :=
    ENNReal.ofReal (‖P j (blockVector B.clock j (arrival A i R h (ket k)))‖ ^ 2)
  rw [releaseShift_tag_eq_detection I cal R t _ (releaseRecoveredTail_measurable _ _)]
  calc
    _ ≤ ∑' j : ShiftDyad B, ∑ k : Fin 3, w k j := by
      apply ENNReal.tsum_le_tsum
      intro j
      let D : Letters.E →ₗ[ℂ] (B.clock.H j).E :=
        (P j).toLinearMap.comp (((B.clock.put j).toContinuousLinearMap.adjoint).toLinearMap.comp
          ((f.regular.trans f.particle).symm.toLinearMap.comp (arrival A i R h).toLinearMap))
      have hD := QG.Scalar.Binding.squared_defect_le_columns
        (EuclideanSpace.basisFun (Fin 3) ℂ) D z
      change ENNReal.ofReal (‖D z‖ ^ 2) ≤ ∑ k : Fin 3, ENNReal.ofReal (‖D (ket k)‖ ^ 2)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun (_ : Fin 3) _ => sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hBall : ‖z‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg z) hz 2
      exact hD.trans (mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hBall)
    _ = ∑ k : Fin 3, ∑' j : ShiftDyad B, w k j := by
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ∑ _ : Fin 3, ENNReal.ofReal ((R ^ (m + 1))⁻¹) := Finset.sum_le_sum fun k _ => hL h k
    _ = ENNReal.ofReal (3 * (R ^ (m + 1))⁻¹) := by
      have hn : 0 ≤ (R ^ (m + 1))⁻¹ := by positivity
      rw [← ENNReal.ofReal_sum_of_nonneg (fun (_ : Fin 3) _ => hn)]
      simp
    _ ≤ ENNReal.ofReal ((R ^ m)⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ, mul_inv_rev, ← mul_assoc]
      have hR₀ : 0 < R := by linarith
      have h₃ : 3 * R⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hR₀, one_mul]
        exact hR
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h₃ (inv_nonneg.mpr (pow_nonneg hR₀.le _))

end QG.Scalar.Records
