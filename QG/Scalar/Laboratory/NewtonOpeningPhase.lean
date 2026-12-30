import QG.Scalar.Laboratory.InstalledNewton
import QG.Scalar.Laboratory.NewtonTensorTaylor

/-! Terminal probe RMS and the normalized Newton timing limits. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Boson QG.Recognition
open QG.Scalar.Geometry (lower_X)

open private newton_one_wait newton_label_toAmp from QG.Scalar.Laboratory.InstalledNewton

variable {c : Constants} {x : Realized c}

/-- The terminal RMS estimate on one ray, with strength and wait fixed
before the RMS tolerance and laboratory scale are chosen. -/
def NewtonTerminalRMS (w : Field x) (B : QG.Canonical.Background x) (z h : Label) : Prop :=
  ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
    rms (w.Φ (responseProbe L (amplitude c.hbar h)))
      (x.wait (L * y.2) (launch w (y.1 • z) L))
      (newtonFlowPhase B y.2 (y.1 • z) h) ε

/-- The four signed scalar sums, the two scalar references, and the tensor
trial use the same field and background. -/
def NewtonCalibrationTerminalRMS (w : Field x) (B : QG.Canonical.Background x)
    (p q f : Test) (e : TT) : Prop :=
  (∀ i j : Bool, NewtonTerminalRMS w B
    (fairSign i • momentumPulse p + fairSign j • momentumPulse q) (momentumPulse q)) ∧
  (∀ j : Bool, NewtonTerminalRMS w B (fairSign j • momentumPulse q) (momentumPulse q)) ∧
  NewtonTerminalRMS w B (configPulse f) ((-e,0),0)

private theorem newtonFlowPhase_eventually_small (B : QG.Canonical.Background x)
    (z h : Label) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      |newtonFlowPhase B y.2 (y.1 • z) h| < Real.pi / 2 := by
  let M := 1 + xNorm 6 (energyData c z)
  let V := toAmp c (amplitude c.hbar h)
  have hlim : Tendsto (fun a : ℝ => 2 * normAmp V * (B.bound * (a * M))) (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul] using ((ha.mul_const M).const_mul B.bound).const_mul (2 * normAmp V)
  have hAny : ∀ᶠ t : ℝ in 𝓝[>] 0, True := Eventually.of_forall fun _ => trivial
  filter_upwards [newton_one_wait B z, (hlim.eventually_lt_const (half_pos Real.pi_pos)).prod_mk hAny]
    with y hy hmargin
  let δ := y.1 * M
  obtain ⟨hδ, hsize, hwin⟩ := hy
  have hev := B.evolution _ δ (QG.Canonical.CarrierLabels.smoothLabels c _) hsize hδ
  have hwait := (le_div_iff₀ hδ.1).mpr hwin
  have hX := (hev.1.2 y.2 (abs_le.mp hwait)).2.1 6
  have hsol := (hev.2.2 y.2 hwait).1
  obtain ⟨hX₀, hxnorm⟩ := lower_X (n := 0) (by decide : 0 ≤ 6) hX
  have hAb (u : Amp) : xWeight 0 u = u := by
    funext k
    simp [xWeight, weightedAmp]
  rw [X, hAb] at hX₀
  rw [xNorm, hAb] at hxnorm
  rw [newtonFlowPhase, ell, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  calc
    _ ≤ 2 * ‖pairAmp (B.flow (energyData c (y.1 • z)) y.2) V‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
    _ ≤ 2 * (normAmp (B.flow (energyData c (y.1 • z)) y.2) * normAmp V) :=
      mul_le_mul_of_nonneg_left (pair_bound hX₀ (newton_label_toAmp c h)) (by norm_num)
    _ ≤ 2 * ((B.bound * δ) * normAmp V) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hxnorm.trans hsol) (Real.sqrt_nonneg _)) (by norm_num)
    _ < _ := by simpa only [δ, mul_left_comm, mul_comm, mul_assoc] using hmargin.1

/-- The flow stays on the principal branch and the terminal RMS estimate
gives convergence of the actual one-wait characteristic. -/
theorem newton_ray_phase_limit_of_terminal_rms (w : Field x) (B : QG.Canonical.Background x)
    {z h : Label} (hRms : NewtonTerminalRMS w B z h) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      NewtonPhaseLimit w y.2 (y.1 • z) h (newtonFlowPhase B y.2 (y.1 • z) h) := by
  filter_upwards [newtonFlowPhase_eventually_small B z h, hRms] with y hy hRms
  exact ⟨hy, phaseProbe_tendsto_of_rms w hRms⟩

/-- All seven phase limits hold on one product neighborhood. -/
theorem newton_timing_limits_of_terminal_rms (w : Field x) (B : QG.Canonical.Background x)
    {p q f : Test} {e : TT} (hRms : NewtonCalibrationTerminalRMS w B p q f e) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      NewtonTimingLimits w p q f e y.1 y.2 (newtonFlowPhase B y.2) := by
  obtain ⟨hpair, href, htensor⟩ := hRms
  have hp (i j : Bool) := newton_ray_phase_limit_of_terminal_rms w B (hpair i j)
  have hr (j : Bool) := newton_ray_phase_limit_of_terminal_rms w B (href j)
  have ht := newton_ray_phase_limit_of_terminal_rms w B htensor
  filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hp i),
    Filter.eventually_all.mpr hr, ht] with y hpy hry hty
  refine ⟨fun i j => ?_, hty⟩
  simpa only [smul_add, mul_smul] using And.intro (hpy i j) (hry j)

/-- The terminal limits and the two normalized classical error bounds
give the timing premise of `newton_calibration_of_limits` for one datum. -/
theorem newton_calibration_timing_of_flow (w : Field x)
    (B : QG.Canonical.Background x) {p q f : Test} {e : TT}
    (hCal : calibrationData p q f e)
    (limits : ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      NewtonTimingLimits w p q f e y.1 y.2 (newtonFlowPhase B y.2)) :
    ∃ (θ : ℝ × ℝ → Label → Label → ℝ) (K : ℝ), 0 < K ∧
      ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
        NewtonTimingLimits w p q f e y.1 y.2 (θ y) ∧
        |scalarNewtonCenter c p q y.1 y.2 (θ y) - c.G| ≤ K * (y.1^2 + y.2^2) ∧
        |tensorNewtonCenter c f e y.1 y.2 (θ y) - c.kappa| ≤ K * (y.1^2 + y.2^2) := by
  obtain ⟨K, hK, hF⟩ := newtonFlowForceBounds_of_reversal B (newtonFlowMomentumReversal B) hCal
  refine ⟨(fun y => newtonFlowPhase B y.2), K, hK, ?_⟩
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  filter_upwards [limits, hF, hpos.prod_mk hpos]
    with y hlim hF hy
  let D := 14 * Real.pi * y.1^3 * y.2 * linkEnergy q p
  let T := y.1^2 * y.2 * forcePair f e / 2
  obtain ⟨ha, hwait⟩ := hy
  have hd : 0 < D := by
    dsimp only [D]
    have hlink := (calibration_links_pos hCal).2
    positivity
  have ht : 0 < T := by
    dsimp only [T]
    have hpair := hCal.2.2.2.2.2
    positivity
  refine ⟨hlim, ?_, ?_⟩
  · have he : scalarNewtonCenter c p q y.1 y.2 (newtonFlowPhase B y.2) - c.G =
        -(scalarSignAverage p q y.1 (fun z h => c.hbar * newtonFlowPhase B y.2 z h) + D * c.G) / D := by
      change -_ / D - c.G = _
      field_simp [hd.ne']
      ring
    rw [he, abs_div, abs_neg, abs_of_pos hd, div_le_iff₀ hd]
    exact hF.1.trans_eq (mul_comm _ _)
  · have he : tensorNewtonCenter c f e y.1 y.2 (newtonFlowPhase B y.2) - c.kappa =
        (c.hbar * newtonFlowPhase B y.2 (y.1 • configPulse f) ((-e,0),0) - T * c.kappa) / T := by
      have ht' : y.1^2 * y.2 * forcePair f e = 2 * T := by dsimp only [T]; ring
      rw [tensorNewtonCenter, ht']
      field_simp [ht.ne']
    rw [he, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact hF.2.trans_eq (mul_comm _ _)

/-- Terminal RMS comparisons imply the simultaneous phase limits used
in the calibration timing test. -/
theorem newton_calibration_timing_of_terminal_rms (w : Field x)
    (B : QG.Canonical.Background x) {p q f : Test} {e : TT}
    (hCal : calibrationData p q f e) (hRms : NewtonCalibrationTerminalRMS w B p q f e) :
    ∃ (θ : ℝ × ℝ → Label → Label → ℝ) (K : ℝ), 0 < K ∧
      ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
        NewtonTimingLimits w p q f e y.1 y.2 (θ y) ∧
        |scalarNewtonCenter c p q y.1 y.2 (θ y) - c.G| ≤ K * (y.1^2 + y.2^2) ∧
        |tensorNewtonCenter c f e y.1 y.2 (θ y) - c.kappa| ≤ K * (y.1^2 + y.2^2) :=
  newton_calibration_timing_of_flow w B hCal (newton_timing_limits_of_terminal_rms w B hRms)

end QG.Scalar.Laboratory
