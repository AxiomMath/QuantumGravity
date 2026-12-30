import QG.Scalar.Measurements.Survey.Estimation.PilotTotal
import QG.Scalar.Measurements.Survey.Apparatus.PilotPlacementLoss

/-! Uniform conversion of the physical pilot RMS to the calibrated parameter. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition
open private pilotPlacement_probability_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotPlacementLoss

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}

/-- The retained physical records have unit mass on every pilot input state. -/
theorem pilot_probability_sum (T : PilotPlan w P N L C) (σ : State x.H) :
    (∑ r ∈ T.records, T.probability σ r) = 1 := by
  unfold PilotPlan.probability
  rw [← Complex.re_sum]
  change (∑ r ∈ T.records, readFunctional σ ((T.outcome r).adjoint * T.outcome r)).re = 1
  rw [← map_sum, pilot_total T]
  change (σ.read 1).re = 1
  rw [readOne, Complex.one_re]

private def weightedRead (σ : State x.H) (f : P.box → ℝ) :
    EuclideanSpace ℝ ↥T.records :=
  WithLp.toLp 2 fun r : ↥T.records => Real.sqrt (T.probability σ r.val) * f (T.estimate r.val)

private theorem norm_weightedRead (σ : State x.H) (f : P.box → ℝ) :
    ‖weightedRead (T := T) σ f‖ = T.rms σ f := by
  rw [EuclideanSpace.norm_eq, PilotPlan.rms]
  simp only [weightedRead, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (pilotPlacement_probability_nonneg σ _)]
  exact congrArg Real.sqrt (Finset.sum_coe_sort T.records
    (fun r => T.probability σ r * f (T.estimate r) ^ 2))

private theorem rms_le_affine (σ : State x.H) {f g : P.box → ℝ} {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (h : ∀ y, |f y| ≤ a * g y + d) :
    T.rms σ f ≤ a * T.rms σ g + d := by
  have hmono : T.rms σ f ≤ T.rms σ (fun y => a * g y + d) := by
    unfold PilotPlan.rms
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (pilotPlacement_probability_nonneg σ r)
    rw [← sq_abs (f (T.estimate r))]
    exact pow_le_pow_left₀ (abs_nonneg _) (h (T.estimate r)) 2
  refine hmono.trans ?_
  have hsplit :
      weightedRead (T := T) σ (fun y => a * g y + d) =
        a • weightedRead (T := T) σ g + d • weightedRead (T := T) σ (fun _ => 1) := by
    apply PiLp.ext
    intro r
    simp only [weightedRead, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hone : T.rms σ (fun _ => 1) = 1 := by
    simp only [PilotPlan.rms, one_pow, mul_one, pilot_probability_sum T σ, Real.sqrt_one]
  rw [← norm_weightedRead, hsplit]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hd,
      norm_weightedRead, norm_weightedRead, hone, mul_one])

private theorem prior_first_abs_le (β : P.box) :
    |β.val.1| ≤ P.center.1 + P.radius := by
  have hβ : ‖β.val - P.center‖ ≤ P.radius := by
    simpa only [Prior.box, Metric.mem_closedBall, dist_eq_norm] using β.property
  have hCoord : |β.val.1 - P.center.1| ≤ ‖β.val - P.center‖ := by
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using
      (le_max_left ‖(β.val - P.center).1‖ ‖(β.val - P.center).2‖)
  have hFirst := hCoord.trans hβ
  have hPositive := P.positive.2.1
  rw [abs_le] at hFirst ⊢
  constructor <;> linarith [hFirst.1, hFirst.2, P.positive.1]

/-- A parameter RMS bound on the occupied state supplies both tests in
Accuracy, with one explicit allowance for every admissible gravity calibration. -/
theorem accuracy_of_parameter_rms (T : PilotPlan w P N L C) (β : P.box) (σ : State x.H)
    {B : ℝ} (hRms : T.rms σ (fun y => ‖y.val - β.val‖) ≤ B * (N : ℝ)^(-4 : ℤ))
    (hC : B ≤ C)
    (hConv : B / (Real.pi * (c.G / 2)) +
      (P.center.1 + P.radius) / (Real.pi * (c.G / 2) * c.G) ≤ C) :
    Accuracy T β σ := by
  let u := (N : ℝ)^(-4 : ℤ)
  have hu : 0 ≤ u := zpow_nonneg (Nat.cast_nonneg N) _
  refine ⟨hRms.trans (mul_le_mul_of_nonneg_right hC hu), ?_⟩
  intro G hG hClose
  have hG₀ : 0 < c.G / 2 := half_pos c.gravity
  have hGpos : 0 < G := hG₀.trans_le hG
  have hπG : 0 < Real.pi * G := mul_pos Real.pi_pos hGpos
  have hDen : 0 < Real.pi * (c.G / 2) := mul_pos Real.pi_pos hG₀
  have hDenLe : Real.pi * (c.G / 2) ≤ Real.pi * G :=
    mul_le_mul_of_nonneg_left hG Real.pi_pos.le
  have hRadius : 0 ≤ P.center.1 + P.radius :=
    (abs_nonneg β.val.1).trans (prior_first_abs_le β)
  let a := 1 / (Real.pi * (c.G / 2))
  let d := (P.center.1 + P.radius) / (Real.pi * (c.G / 2) * c.G)
  have ha : 0 ≤ a := div_nonneg zero_le_one hDen.le
  have hd : 0 ≤ d := div_nonneg hRadius (mul_nonneg hDen.le c.gravity.le)
  have hPoint (y : P.box) :
      |y.val.1 / (Real.pi * G) - β.val.1 / (Real.pi * c.G)| ≤
        a * ‖y.val - β.val‖ + d * u := by
    have hCoord : |y.val.1 - β.val.1| ≤ ‖y.val - β.val‖ := by
      simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using
        (le_max_left ‖(y.val - β.val).1‖ ‖(y.val - β.val).2‖)
    have hEq : y.val.1 / (Real.pi * G) - β.val.1 / (Real.pi * c.G) =
        (y.val.1 - β.val.1) / (Real.pi * G) +
          β.val.1 * (c.G - G) / (Real.pi * G * c.G) := by
      field_simp [Real.pi_pos.ne', hGpos.ne', c.gravity.ne']
      ring
    rw [hEq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hπG]
      exact (div_le_div₀ (norm_nonneg _) hCoord hDen hDenLe).trans_eq (by
        simp only [a, div_eq_mul_inv, one_mul, mul_comm])
    · rw [abs_div, abs_mul, abs_sub_comm c.G G, abs_of_pos (mul_pos hπG c.gravity)]
      have hNum := mul_le_mul (prior_first_abs_le β) hClose (abs_nonneg _) hRadius
      exact (div_le_div₀ (mul_nonneg hRadius hu) hNum
        (mul_pos hDen c.gravity) (mul_le_mul_of_nonneg_right hDenLe c.gravity.le)).trans_eq (by
          dsimp [d]
          ring)
  change T.rms σ (fun y => y.val.1 / (Real.pi * G) - β.val.1 / (Real.pi * c.G)) ≤ C * u
  calc
    _ ≤ a * T.rms σ (fun y => ‖y.val - β.val‖) + d * u :=
      rms_le_affine σ ha (mul_nonneg hd hu) hPoint
    _ ≤ a * (B * u) + d * u := add_le_add (mul_le_mul_of_nonneg_left hRms ha) le_rfl
    _ = (B / (Real.pi * (c.G / 2)) + d) * u := by dsimp [a]; ring
    _ ≤ C * u := mul_le_mul_of_nonneg_right hConv hu

end QG.Scalar.Measurements.Stations
