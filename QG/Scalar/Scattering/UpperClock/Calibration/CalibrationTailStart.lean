import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGate
import QG.Canonical.CellReserve

/-! A common reserve floor for the late calibration rows and a bound on the
possible stage labels at each fixed scale. -/

noncomputable section
open Filter Set
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical.RadialDelay Canonical.CellReserve

theorem exists_start_floor (c : Constants) :
    ∃ floor : ℝ, ∀ {M : UpperMesh} (C : Blocks M) (W : Windows),
      C.a ≤ 4 → floor < C.Eres → (∀ r, 3 ≤ W.stage r) →
      (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) →
      ∀ d ≥ C.trialPower, Late c W d := by
  have hPow : Tendsto (fun d : ℕ => (2 : ℝ)^d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (late_stage.and ((eventually_ge_atTop (4 : ℕ)).and
      (hPow.eventually (eventually_gt_atTop (4*c.hbar)))))
  refine ⟨(2 : ℝ)^N, ?_⟩
  intro M C W hA hFloor hStage hSlow d hd
  have hReserve : C.Eres ≤ (2 : ℝ)^C.trialPower := calc
    C.Eres = C.a * (2 : ℝ)^C.trialPower / 4 := rfl
    _ ≤ 4 * (2 : ℝ)^C.trialPower / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) (by norm_num)
    _ = (2 : ℝ)^C.trialPower := by ring
  have hTrial : N ≤ C.trialPower := by
    apply le_of_not_gt
    intro h
    exact (not_le_of_gt (hFloor.trans_le hReserve))
      (pow_le_pow_right₀ (by norm_num) h.le)
  have hReserveD : C.Eres ≤ (2 : ℝ)^d :=
    hReserve.trans (pow_le_pow_right₀ (by norm_num) hd)
  obtain ⟨hSmall, hFar, hLarge⟩ := hN d (hTrial.trans hd)
  exact ⟨hStage _, hSmall _ (hSlow _ hReserveD), hFar, hLarge⟩

theorem finite_stages {ι : Type*} (W : ι → Windows) (first : ℕ)
    (h : ∀ a, ∀ r ≥ (2 : ℝ)^first, ((W a).stage r : ℝ) ≤ 1 + Real.log (1+r))
    (r : ℝ) : (Set.range (fun a => (W a).stage r)).Finite := by
  let R := max r ((2 : ℝ)^first)
  obtain ⟨N, hN⟩ := exists_nat_ge (1 + Real.log (1+R))
  refine (finite_Iic N).subset ?_
  rintro _ ⟨a, rfl⟩
  have hStage : (W a).stage r ≤ (W a).stage R := (W a).increasing (le_max_left _ _)
  exact hStage.trans (Nat.cast_le.mp ((h a R (le_max_right _ _)).trans hN))

end QG.Scalar.Scattering.ParticleCalibration
