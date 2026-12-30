import QG.Scalar.Measurements.Survey.Rim.PilotRimReturnError
import QG.Scalar.Measurements.Survey.Rim.PilotChosenPulseTrain
import QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule
import QG.Scalar.Measurements.Survey.Rim.PilotRimCancellationScale
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Rim calibration and impulse control for the chosen schedules. -/

noncomputable section

open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations Filter MeasureTheory Set
open QG.ScalarModel.Stations (Record gridScale frequency faceSlopes)
open QG.Scalar.Laboratory.PilotRimPhaseComparison

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

private theorem chosenRim_absIntegral (h : ℝ → ℝ) (start : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (∫ t, |h ((t-start)/τ)/τ|) = ∫ t, |h t| := by
  simp_rw [abs_div, abs_of_pos hτ]
  rw [integral_div, integral_sub_right_eq_self (fun t => |h (t/τ)|) start,
    Measure.integral_comp_div (fun t => |h t|) τ, abs_of_pos hτ, smul_eq_mul,
    mul_div_cancel_left₀ _ hτ.ne']

private theorem chosenRim_impulse_mono {g : ℝ → Amp} {h : ℝ → ℝ} {a b : ℝ}
    (hImpulse : impulseBound g h a) (hBound : a ≤ b) : impulseBound g h b := by
  obtain ⟨hAmp, hInt, f, hf, hIntegral, hNorm⟩ := hImpulse
  exact ⟨hAmp, hInt, f, hf, hIntegral, hNorm.trans hBound⟩

/-- The same pre-cap constant pays both the divided return error and
the signed impulse estimate of each installed rim arm. -/
theorem pilotChosenRim (D : PilotSettings.Design) (κ : Fin 6 → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B ≥ (1:ℝ), ∀ C ≥ B, ∀ {N : ℕ}, 0 < N →
      ∀ {t₀ L : ℝ} (A : PilotChosenSchedule D κ N t₀ C)
        (T : PilotPlan w P N L C) (S : History → Tangent),
      T.h₀ = pilotChosenPulse → T.design = D →
      ∀ (i : Fin 6), i.val < 2 → T.K i = κ i * frequency N i → 0 < T.K i →
      ∀ (r : Record) (β : P.box) {ε : ℝ},
      let a := T.arms i r
      let g := returnedAxis S P a β.val
      let f := fun p : ℝ × ℝ => (pairAmp (g p.1) (g p.2)).im
      let U := Icc (0:ℝ) a.stop ×ˢ Icc (0:ℝ) a.stop
      let Z := faceSlopes (P.D β.val).g b
      a.start = A.start i → a.stop = A.stop i →
      (∀ t, Amplitude (g t)) →
      (∀ p ∈ U, DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ (fderiv ℝ f) p ∧
        ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M*(T.K i)^2) →
      (∀ t ∈ Icc a.start a.stop, ContDiffAt ℝ 48 (fun s => ampLp (g s)) t ∧
        ‖iteratedDeriv 48 (fun s => ampLp (g s)) t‖ ≤ M*(T.K i)^48) →
      |ScalarModel.Stations.slope g (T.K i) - (if i = 0 then Z.1 else Z.2)| ≤ ε →
      rim S T i a β (ε + B*gridScale N) ∧ impulseBound g a.h (B*((N:ℝ)^2)⁻¹) := by
  obtain ⟨δ, hδ, hDenLower⟩ := exists_pilotChosenPulse_rimDenominator (w := w) (P := P) D
  let mass := ∫ t, |pilotChosenPulse t|
  have hMass : 0 ≤ mass := integral_nonneg fun _ => abs_nonneg _
  have hMassInterval : (∫ t in (0:ℝ)..1, |pilotChosenPulse t|) = mass := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hZero : pilotChosenPulse t = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      ht (Ioo_subset_Ioc_self (pilotChosenPulse_shape.2.1 hs))
    rw [hZero, abs_zero]
  let stopFactor (i : Fin 6) := pilotChosenRimStartFactor D κ i + D.rimX (decide (i ≠ 0))
  let returnCoeff (i : Fin 6) := 2*M*(stopFactor i)^2*mass^2 / δ
  let impulseCoeff (i : Fin 6) :=
    (M * (D.rimX (decide (i ≠ 0)))^48 / (47 : ℕ).factorial) * mass
  have hReturnCoeff (i : Fin 6) : 0 ≤ returnCoeff i := by dsimp only [returnCoeff]; positivity
  have hImpulseCoeff (i : Fin 6) : 0 ≤ impulseCoeff i := by dsimp only [impulseCoeff]; positivity
  let B := 1 + (returnCoeff 0 + returnCoeff 1) + (impulseCoeff 0 + impulseCoeff 1)
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith [hReturnCoeff 0, hReturnCoeff 1, hImpulseCoeff 0, hImpulseCoeff 1]
  refine ⟨B, hB, ?_⟩
  intro C hC N hN t₀ L A T S hPulse hDesign i hi hCarrier hK r β ε
    a g f U Z hDateStart hDateStop hAmp hSmooth hDeriv hShell
  have hCase : i = 0 ∨ i = 1 := by
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hReturnB : returnCoeff i ≤ B := by
    rcases hCase with h | h <;> rw [h] <;> dsimp only [B] <;>
      linarith [hReturnCoeff 0, hReturnCoeff 1, hImpulseCoeff 0, hImpulseCoeff 1]
  have hImpulseB : impulseCoeff i ≤ B := by
    rcases hCase with h | h <;> rw [h] <;> dsimp only [B] <;>
      linarith [hReturnCoeff 0, hReturnCoeff 1, hImpulseCoeff 0, hImpulseCoeff 1]
  have hGrid : 0 < gridScale N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hStart : 0 ≤ a.start := by rw [hDateStart]; exact (A.ready_pos.trans (A.ready_lt_start i)).le
  have hStop : a.stop = stopFactor i * gridScale N / T.K i := by
    rw [hDateStop, A.rimStop i hi, A.rimStart i hi]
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
    hDenLower T hPulse (congrArg PilotSettings.Design.rimX hDesign) i hi r
  have hDenPos : 0 < rimDenominator T i a := (mul_pos hδ hGrid).trans_le hDen
  obtain ⟨hInt, hReturn⟩ :=
    pilotRimReturnError S a β.val hStart (mul_nonneg hM (sq_nonneg (T.K i))) hAmp hSmooth
  have hRaw : ‖∫ p, returnedRimResidual S P a β.val p‖ ≤ 2*M*(stopFactor i)^2*(gridScale N)^2*mass^2 := by
    refine hReturn.trans_eq ?_
    rw [hStop, hAbs]
    field_simp [hK.ne']
  have hQuot : ‖(∫ p, returnedRimResidual S P a β.val p) / rimDenominator T i a‖ ≤ B*gridScale N := by
    rw [norm_div, Real.norm_of_nonneg hDenPos.le]
    calc
      _ ≤ (2*M*(stopFactor i)^2*(gridScale N)^2*mass^2)/(δ*gridScale N) :=
        (div_le_div_of_nonneg_right hRaw hDenPos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hGrid) hDen)
      _ = returnCoeff i * gridScale N := by
        dsimp only [returnCoeff]
        field_simp [hδ.ne', hGrid.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hReturnB hGrid.le
  let target := if i = 0 then Z.1 else Z.2
  have hPhase := divided_phase_error_of_shell (S := S) (T := T) i hi r β.val hK.ne' hDenPos.ne'
    hInt (target := target) (εshell := ε) (εreturn := B*gridScale N)
    (by simpa only [Real.norm_eq_abs, target] using hShell) hQuot
  have hCancellation : impulseBound g a.h (impulseCoeff i * ((N:ℝ)^2)⁻¹) := by
    simpa only [impulseCoeff, hPulse, hDesign, hMassInterval] using
      pilotRimCancellation_impulse_of_deriv T S β.val i hi r hM hAmp
        (fun t ht => (hDeriv t ht).1) (fun t ht => (hDeriv t ht).2)
  have hImpulse : impulseBound g a.h (B * ((N:ℝ)^2)⁻¹) :=
    chosenRim_impulse_mono hCancellation (mul_le_mul_of_nonneg_right hImpulseB (by positivity))
  have hCapImpulse : impulseBound g a.h (C*(gridScale N)^48) := by
    rw [pilotRimCancellation_gridScale_pow]
    exact chosenRim_impulse_mono hImpulse (mul_le_mul_of_nonneg_right hC (by positivity))
  refine ⟨⟨hDenPos, hShell.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hB) hGrid.le)),
    ?_, hCapImpulse⟩, hImpulse⟩
  simpa only [Canonical.Stations.phase, target, Real.norm_eq_abs] using hPhase

end QG.Scalar.Measurements.Stations
