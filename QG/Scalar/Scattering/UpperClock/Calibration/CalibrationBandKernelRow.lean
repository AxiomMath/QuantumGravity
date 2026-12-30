import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandKernel
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness

/-! The row laws of the laboratory band entry and its action on protected vectors. -/

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition Canonical RadialDelay FittedCartesianSymmetry FittedOrderedSymmetry
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private Physical.smul from QG.Scalar.Scattering.UpperClock.Calibration.FittedOrderedSymmetry

variable {c : Constants} (x : Realized c)

private theorem BandKernel.lab_spec {j : ℕ} (P : BandKernel c j) (d : ℕ) :
    IsSelfAdjoint (P.lab x d) ∧
    (∀ B : Set Space3, MeasurableSet B →
      Commute (P.lab x d) (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
    CellFrame.decaysOnFree x (P.lab x d) := by
  have hp : 0 < (2 : ℝ)^d := by positivity
  exact trialFockDilation_operator x hp
    (trialPairedWindowedFockRow_selfAdjoint x (unitBand_measurable j) (width_pos j).le
      P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j)
      (countSwitch c j) (countSwitch_le c j))
    (fun _ hB => trialPairedWindowedFockRow_spatial x (unitBand_measurable j) (width_pos j).le
      P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j)
      (countSwitch c j) (countSwitch_le c j) hB)
    (trialPairedWindowedFockRow_decayOnFree x (unitBand_measurable j) (width_pos j).le
      P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j)
      (countSwitch c j) (countSwitch_le c j) (trialPhysicalLogCutoff c))

private theorem BandKernel.lab_exterior (W : Windows) (d : ℕ)
    (P : BandKernel c (W.stage (2^d))) (hl : Late c W d) (n : ℕ) (hn : d ≤ n)
    (E N : ℝ) :
    Commute (P.lab x d) (exteriorCut x (hardEnergy_measurable c) E) ∧
    Commute (P.lab x d) (exteriorCut x (softCount_measurable (2*n)) N) := by
  let j := W.stage (2^d)
  have hr : 0 < (2 : ℝ)^d := by positivity
  have hLower : ((2 : ℝ)^(2*n))⁻¹ ≤ ((2 : ℝ)^(2*d))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hn))
  have hLeg {u : Space3} (hu : u ∈ unitBand j) :
      ‖((2 : ℝ)^d)⁻¹ • u‖ ∈ Icc ((2 : ℝ)^(2*n))⁻¹ 1 := by
    have hu' : ((2 : ℝ)^d)⁻¹ • u ∈ band d j := by
      change (2 : ℝ)^d • (((2 : ℝ)^d)⁻¹ • u) ∈ unitBand j
      simpa only [smul_inv_smul₀ hr.ne'] using hu
    have hb := hl.band_le hu'
    exact ⟨hLower.trans hb.1, hb.2⟩
  exact carriedPairedRow_exterior_band x (unitBand_measurable j) (width_pos j).le
    P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j)
    (countSwitch c j) (countSwitch_le c j) (2*n) E N
    (fun a b {_} hz => ⟨fun t => hLeg ((P.support a b hz).1 t),
      fun t => hLeg ((P.support a b hz).2 t)⟩)

private theorem BandKernel.lab_skew_physical {j : ℕ} (P : BandKernel c j) (d : ℕ) :
    Physical x (Complex.I • P.lab x d) := by
  have hr : 0 < (2 : ℝ)^d := by positivity
  have hp : Physical x (Complex.I • P.paired x d) :=
    trialPairedWindowedFockRow_skew_physical x (unitBand_measurable j) (unitBand_invariant j)
      (width_pos j).le P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j)
      (countSwitch c j) (countSwitch_le c j) P.rotation P.sign P.mate
  have hc := carry_scaling_physical (x := x) hr hp
  have hEq : carry (x.F.scaling ((2 : ℝ)^d)) (Complex.I • P.paired x d) =
      Complex.I • P.lab x d := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [BandKernel.lab, carryApply, smul_apply, map_smul]
  exact hEq ▸ hc

theorem BandKernel.row (W : Windows) (start D : ℝ) (d : ℕ)
    (P : BandKernel c (W.stage (2^d))) (hl : Late c W d) :
    Row x d (P.entry x W start D d) := by
  let G := gate x W start D d
  let T := P.lab x d
  let s := ((2 : ℝ)^d)^2
  have hG : IsSelfAdjoint G := gate_selfAdjoint x W start D d
  obtain ⟨hT, hSpatial, hDecay⟩ := P.lab_spec x d
  have hSandwich {U : Op x.H} (hGU : Commute G U) (hTU : Commute T U) :
      Commute (s • (G * T * G)) U :=
    ((hGU.mul_left hTU).mul_left hGU).smul_left s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change star (s • (G * T * G)) = s • (G * T * G)
    rw [star_smul, star_trivial, star_mul, star_mul, hG.star_eq, hT.star_eq, ← mul_assoc]
  · change windowCut x d * (s • (G * T * G)) = s • (G * T * G)
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, gate_active x W start D d hl]
  · intro b
    exact hSandwich (gate_exterior x W start D d (hardEnergy_measurable c) b)
      (P.lab_exterior x W d hl d le_rfl b 0).1
  · intro n hn b
    exact hSandwich (gate_exterior x W start D d (softCount_measurable (2*n)) b)
      (P.lab_exterior x W d hl n hn 0 b).2
  · intro out v
    have h := ((G.continuous.tendsto 0).comp (hDecay out (G v))).const_smul s
    rw [map_zero, smul_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    change s • G (T (x.F.free t (G v))) = s • G (T (G (x.F.free t v)))
    have ht := DFunLike.congr_fun (gate_free x W start D d t).eq v
    change G (x.F.free t v) = x.F.free t (G v) at ht
    rw [ht]
  · intro S
    apply motion_of_physical
    · have hPhysG : Physical x G := gate_physical x W start D d
      have hPhysT : Physical x (Complex.I • T) := P.lab_skew_physical x d
      change Physical x (Complex.I • (s • (G * T * G)))
      rw [smul_comm Complex.I s, ← smul_mul_assoc Complex.I (G * T) G,
        ← mul_smul_comm Complex.I G T]
      exact Physical.smul (physical_mul (physical_mul hPhysG hPhysT) hPhysG) s
    · intro B hB
      exact (hSandwich (gate_spatial x W start D d B hB) (hSpatial B hB)).smul_left Complex.I

theorem BandKernel.protected (W : Windows) (start D : ℝ) (d : ℕ)
    (P : BandKernel c (W.stage (2^d))) (hl : Late c W d)
    {v : x.H.E} (hv : Protected x W start v) : P.entry x W start D d v = 0 := by
  change ((2 : ℝ)^d)^2 • (gate x W start D d (P.lab x d (gate x W start D d v))) = 0
  rw [gate_protected x W start D d hl hv, map_zero, map_zero, smul_zero]

end QG.Scalar.Scattering.ParticleCalibration
