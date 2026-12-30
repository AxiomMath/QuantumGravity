import QG.Scalar.Measurements.Survey.Rim.PilotChosenRim

/-! The divided return estimate with the independently checked impulse. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.PilotSettings QG.Scalar.Laboratory.PilotRimPhaseComparison
open QG.ScalarModel.Stations (Record gridScale frequency faceSlopes)
open Set MeasureTheory
open scoped Interval

open private chosenRim_absIntegral from QG.Scalar.Measurements.Survey.Rim.PilotChosenRim

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

/-- The measured divisor and scheduled dates transfer the skew Hessian to
the original phase. The impulse estimate uses the same arm and pulse. -/
theorem pilotRimGridCalibration_return_rimX (D : Design) (κ : Fin 6 → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B ≥ (1:ℝ), ∀ U ≥ B, ∀ {C : ℝ} {N : ℕ}, 0 < N →
      ∀ {t₀ L : ℝ} (A : PilotChosenSchedule D κ N t₀ C)
        (T : PilotPlan w P N L C) (S : History → Tangent),
      T.h₀ = pilotChosenPulse → T.design.rimX = D.rimX →
      ∀ (i : Fin 6), i.val < 2 → T.K i = κ i * frequency N i → 0 < T.K i →
      ∀ (r : Record) (β : P.box) {ε : ℝ},
      let a := T.arms i r
      let g := returnedAxis S P a β.val
      let f := fun p : ℝ × ℝ => (pairAmp (g p.1) (g p.2)).im
      let dates := Icc (0:ℝ) a.stop ×ˢ Icc (0:ℝ) a.stop
      let Z := faceSlopes (P.D β.val).g b
      a.start = A.start i → a.stop = A.stop i →
      (∀ t, Amplitude (g t)) →
      (∀ p ∈ dates, DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ (fderiv ℝ f) p ∧
        ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M*(T.K i)^2) →
      impulseBound g a.h (C*(gridScale N)^48) →
      |ScalarModel.Stations.slope g (T.K i) - (if i = 0 then Z.1 else Z.2)| ≤ ε →
      rim S T i a β (ε + U*gridScale N) := by
  obtain ⟨δ,hδ,hDenLower⟩ := exists_pilotChosenPulse_rimDenominator (w := w) (P := P) D
  let mass := ∫ t, |pilotChosenPulse t|
  let stopFactor (i : Fin 6) := pilotChosenRimStartFactor D κ i + D.rimX (decide (i ≠ 0))
  let coeff (i : Fin 6) := 2*M*(stopFactor i)^2*mass^2/δ
  have hCoeff (i : Fin 6) : 0 ≤ coeff i := by dsimp only [coeff]; positivity
  let B := max 1 (∑ i, coeff i)
  have hB (i : Fin 6) : coeff i ≤ B :=
    (Finset.single_le_sum (f := coeff) (fun j _ => hCoeff j) (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨B,le_max_left _ _,?_⟩
  intro U hU C N hN t₀ L A T S hPulse hDesign i hi hCarrier hK r β ε
    a g f dates Z hStartDate hStopDate hAmp hHessian hImpulse hShell
  have hGrid : 0 < gridScale N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hStart : 0 ≤ a.start := by rw [hStartDate]; exact (A.ready_pos.trans (A.ready_lt_start i)).le
  have hStop : a.stop = stopFactor i * gridScale N / T.K i := by
    rw [hStopDate, A.rimStop i hi, A.rimStart i hi]
    simp only [stopFactor, pilotChosenRimDuration, pilotChosenShortUnit, ← hCarrier]
    ring
  let τ := a.stop - a.start
  have hτ : 0 < τ := sub_pos.mpr a.forward
  have hProfile : a.h = (fun t => pilotChosenPulse ((t-a.start)/τ)/τ) := by
    simpa only [hPulse] using (installed_rim_profile (T := T) i hi r).1
  have hAbs : (∫ t, |a.h t|) = mass := by
    rw [hProfile]
    exact chosenRim_absIntegral pilotChosenPulse a.start hτ
  have hDen : δ * gridScale N ≤ rimDenominator T i a :=
    hDenLower T hPulse hDesign i hi r
  have hDenPos : 0 < rimDenominator T i a := (mul_pos hδ hGrid).trans_le hDen
  obtain ⟨hInt,hReturn⟩ := pilotRimReturnError S a β.val hStart (mul_nonneg hM (sq_nonneg (T.K i)))
    hAmp hHessian
  have hRaw : ‖∫ p, returnedRimResidual S P a β.val p‖ ≤ 2*M*(stopFactor i)^2*(gridScale N)^2*mass^2 := by
    refine hReturn.trans_eq ?_
    rw [hStop, hAbs]
    field_simp [hK.ne']
  have hQuot : ‖(∫ p, returnedRimResidual S P a β.val p) / rimDenominator T i a‖ ≤ U*gridScale N := by
    rw [norm_div, Real.norm_of_nonneg hDenPos.le]
    calc
      _ ≤ (2*M*(stopFactor i)^2*(gridScale N)^2*mass^2)/(δ*gridScale N) :=
        (div_le_div_of_nonneg_right hRaw hDenPos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hGrid) hDen)
      _ = coeff i * gridScale N := by
        dsimp only [coeff]
        field_simp [hδ.ne', hGrid.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hB i).trans hU) hGrid.le
  let target := if i = 0 then Z.1 else Z.2
  have hPhase := divided_phase_error_of_shell (S := S) (T := T) i hi r β.val hK.ne' hDenPos.ne'
    hInt (target := target) (εshell := ε) (εreturn := U*gridScale N)
    (by simpa only [Real.norm_eq_abs,target] using hShell) hQuot
  have hU₀ : 0 ≤ U := zero_le_one.trans ((le_max_left _ _).trans hU)
  refine ⟨hDenPos,hShell.trans (le_add_of_nonneg_right (mul_nonneg hU₀ hGrid.le)),?_ ,hImpulse⟩
  simpa only [Canonical.Stations.phase,target,Real.norm_eq_abs] using hPhase

theorem pilotRimGridCalibration_return (D : Design) (κ : Fin 6 → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B ≥ (1:ℝ), ∀ U ≥ B, ∀ {C : ℝ} {N : ℕ}, 0 < N →
      ∀ {t₀ L : ℝ} (A : PilotChosenSchedule D κ N t₀ C)
        (T : PilotPlan w P N L C) (S : History → Tangent),
      T.h₀ = pilotChosenPulse → T.design = D →
      ∀ (i : Fin 6), i.val < 2 → T.K i = κ i * frequency N i → 0 < T.K i →
      ∀ (r : Record) (β : P.box) {ε : ℝ},
      let a := T.arms i r
      let g := returnedAxis S P a β.val
      let f := fun p : ℝ × ℝ => (pairAmp (g p.1) (g p.2)).im
      let dates := Icc (0:ℝ) a.stop ×ˢ Icc (0:ℝ) a.stop
      let Z := faceSlopes (P.D β.val).g b
      a.start = A.start i → a.stop = A.stop i →
      (∀ t, Amplitude (g t)) →
      (∀ p ∈ dates, DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ (fderiv ℝ f) p ∧
        ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M*(T.K i)^2) →
      impulseBound g a.h (C*(gridScale N)^48) →
      |ScalarModel.Stations.slope g (T.K i) - (if i = 0 then Z.1 else Z.2)| ≤ ε →
      rim S T i a β (ε + U*gridScale N) := by
  obtain ⟨B,hB,hReturn⟩ := pilotRimGridCalibration_return_rimX (w := w) (P := P) D κ hM
  refine ⟨B,hB,?_⟩
  intro U hU C N hN t₀ L A T S hPulse hDesign
  exact hReturn U hU hN A T S hPulse (congrArg Design.rimX hDesign)

end QG.Scalar.Measurements.Stations
