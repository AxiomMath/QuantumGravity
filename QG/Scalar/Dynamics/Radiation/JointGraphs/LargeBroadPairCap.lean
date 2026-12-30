import QG.Scalar.Fields.Newton.Cubic.NewtonCubicJointPrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellBounds
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadHalfDecay

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {N : ℕ} {c : Constants}

/-- The translated quadratic is symmetric on the laboratory domain. Its
joint transfer and linear cap price have one constant uniform in the shell and dilation. -/
theorem broad_pair_cap (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (1 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ) {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • f))) →
      let S := completedSectors
      let E := S.jointEnergy (L * c.hbar) 1
      let D := (idealColourEnergyPower S c).domain
      let T := newtonCubicQuadratic C w i hL hf
      let r := idealColourCutRadius w i
      (∀ u v : D, ⟪T u,(v : completedHilbert.E)⟫_ℂ = ⟪(u : completedHilbert.E),T v⟫_ℂ) ∧
      ∀ t ≥ (0 : ℝ), ∀ v : D, E.P (Iic t) v.val = v.val →
        E.P (Iic (t + K * (1 + L / r))) (T v) = T v ∧
          ‖T v‖ ≤ (K * pulseShellCost w i (dilate L (L • f)) * (1 + r / L)) *
            (1 + t) ^ 1 * ‖v.val‖ := by
  obtain ⟨K₀, hK₀, hBands⟩ := newton_cubic_bands C w
  let W := pulseShellWidth w
  have hW₁ : 1 ≤ W := pulseShellWidth_one w
  let K := W + 2 + 3 * K₀ * W
  have hKWidth : W + 2 ≤ K := le_add_of_nonneg_right (by positivity)
  have hKPrice : 3 * K₀ * W ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K, (show (1 : ℝ) ≤ W + 2 by linarith).trans hKWidth, ?_⟩
  intro L hL i f hf hWeighted S E D T r
  let d := L * (2 * w.C₁ / r + c.hbar * (6 / r)) + 2
  let cost := pulseShellCost w i (dilate L (L • f))
  let B := 3 * (K₀ * cost * (W + r / L))
  have hL₀ := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hLabel : Amplitude (dilate L (L • f)) := dilate_valid hL₀ (line_valid hf L)
  have hBand : PulseQuadraticBand S c T r W (K₀ * cost) := by
    unfold T
    rw [newton_cubic_quadratic_eq C w i hL hf hWeighted]
    exact (hBands i).2.2.2 hLabel hWeighted
  have hWidth : d ≤ K * (1 + L / r) := by
    have hShift : d = (L / r) * (W - 1) + 2 := by
      dsimp only [d, W, pulseShellWidth]
      ring
    have h := mul_le_mul_of_nonneg_left (show W - 1 ≤ W + 2 by linarith)
      (div_nonneg hL₀.le hr.le)
    calc
      d ≤ (W + 2) * (1 + L / r) := by rw [hShift]; nlinarith only [h, hW₁]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKWidth (by positivity)
  have hCost : 0 ≤ cost := pulseShellCost_nonnegative w i (dilate L (L • f))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hPriceScale : W + r / L ≤ W * (1 + r / L) := by
    have h := mul_le_mul_of_nonneg_right hW₁ (div_nonneg hr.le hL₀.le)
    nlinarith only [h]
  have hPrice : B ≤ K * cost * (1 + r / L) := by
    calc
      B ≤ 3 * (K₀ * cost * (W * (1 + r / L))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hPriceScale (mul_nonneg hK₀ hCost)) (by norm_num)
      _ = (3 * K₀ * W) * cost * (1 + r / L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKPrice hCost) (by positivity)
  refine ⟨hBand.symmetric, ?_⟩
  intro t ht v hv
  constructor
  · have hOut : E.P (Iic (t + d)) (T v) = T v := by
      simpa only [d, r, add_assoc] using newton_cubic_quadratic_joint C w i hL hf v hv
    calc
      _ = E.P (Iic (t + K * (1 + L / r))) (E.P (Iic (t + d)) (T v)) := congrArg _ hOut.symm
      _ = T v :=
        (DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (add_le_add le_rfl hWidth)).1 _).trans hOut
  · let E₀ := (S.fock (L * c.hbar)).energy
    have hv₀ : E₀.P (Iic t) v.val = v.val := by
      simpa only [one_mul, div_one] using
        newton_cubic_joint_free_cap S (h := L * c.hbar) (L := 1) zero_lt_one
          (by simpa only [one_mul] using hv)
    obtain ⟨z, hz, hzNorm⟩ := reached_wait_capped_power E₀
      (S.energyScale (mul_pos hL₀ c.quantum)).nonnegative ht zero_le_one hv₀
    rw [Real.rpow_one] at hzNorm
    rw [pow_one]
    calc
      ‖T v‖ ≤ B * ‖z‖ := hBand.first hL₀ v hz
      _ ≤ B * ((1 + t) * ‖v.val‖) := mul_le_mul_of_nonneg_left hzNorm hB
      _ = B * (1 + t) * ‖v.val‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPrice (by positivity)) (norm_nonneg _)

/-- The shell cost with its joint cap factors is bounded by the square root
of the two-sided ratio on each retained shell. -/
theorem broad_pair_cover (w : SplittingWindows N c) {L : ℝ} (hL : 1 ≤ L)
    {y : Amp} (p : ℕ) {A : ℝ} (hBounds : BroadShellBounds w L y p A)
    (i : ℕ) (hi : idealColourCutRadius w i ≤ L ^ 32) :
    let r := idealColourCutRadius w i
    (1 + L / r) ^ p * (pulseShellCost w i (dilate L (L • toAmp c y)) * (1 + r / L)) ≤
      2 ^ (p + 1) * A ^ 123 * Real.sqrt (min (L / r) (r / L)) := by
  intro r
  let d := normAmp (idealColourLocalCenter w i (dilate L (L • toAmp c y)))
  let u := wickVertexDyadicStageLength (w.J i)
  have hL₀ := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hA : 0 ≤ A := zero_le_one.trans hBounds.one
  have hd : 0 ≤ d := by unfold d normAmp; positivity
  have hu : 0 ≤ u := by
    have hJ : 1 ≤ w.J i := le_trans (by norm_num) (w.stage i).1
    have hLog : 1 ≤ 1 + Real.log (w.J i) := le_add_of_nonneg_right (Real.log_nonneg hJ)
    dsimp only [u, wickVertexDyadicStageLength]
    linarith [Real.log_nonneg hLog]
  obtain ⟨_, hLength, hCut, hLow⟩ := hBounds.shell i hi
  have hBase : 1 ≤ 1 + 6 * L / r := le_add_of_nonneg_right (by positivity)
  have hCut' : (1 + 6 * L / r) ^ (p + 3) * d ≤ L * A :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hBase (show p + 3 ≤ p + p + 1 + 3 by omega)) hd).trans hCut
  have hDecay := broad_half_decay p hL₀ hr hd hBounds.one hCut' hLow
  change (1 + L / r) ^ p * ((u ^ 122 * r⁻¹ * d) * (1 + r / L)) ≤ _
  calc
    _ = u ^ 122 * (r⁻¹ * d * (1 + L / r) ^ p * (1 + r / L)) := by ring
    _ ≤ u ^ 122 * (2 ^ (p + 1) * A * Real.sqrt (min (L / r) (r / L))) :=
      mul_le_mul_of_nonneg_left hDecay (pow_nonneg hu 122)
    _ ≤ A ^ 122 * (2 ^ (p + 1) * A * Real.sqrt (min (L / r) (r / L))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hLength 122) (by positivity)
    _ = _ := by
      rw [show A ^ 123 = A ^ 122 * A from pow_succ A 122]
      ring

end QG.Scalar.Dynamics.Radiation
