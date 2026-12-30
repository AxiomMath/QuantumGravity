import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Dynamics.Einstein.Rotations.TinyFree
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSquareWeights

/-! Rapid decay above a fixed coherent square gap on a joint graph column. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open private softSquare_linear_weight softSquare_cut_weight softSquare_cut_center
  from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSquareWeights
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private returnLabelCut returnLabelCut_measurable returnLabelCut_tendsto
  weightAmp_indicator amp_indicator_norm_le smul_amp_indicator
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-- A fixed strict square gap gives arbitrary inverse dilation order on a joint
column when the positive soft concentration moments have subpower norms. -/
theorem joint_displaced_square_rapid {H : Hilbert} (S : Sectors H) (c : Constants)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {f : ℕ → Amp} (hf : ∀ n, Amplitude (f n))
    {J η : ℝ} (hη : 0 < η)
    (hCenter : ∀ᶠ n in atTop, responseCoherentSquareCenter (f n) + η ≤ J)
    (hWeights : ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      Amplitude (weightAmp (softConcentrationWeight c m) (f n)) ∧
      normAmp (weightAmp (softConcentrationWeight c m) (f n)) ≤ L n ^ ε)
    {v : ℕ → H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ‖responseSquareCut S J (S.scaling (L n) (S.displacement (L n • f n) (v n)))‖ ≤
        L n ^ (-a) := by
  intro a _
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (a + 2))
  obtain ⟨C₀, hC₀, hGraph⟩ := hv (2*N) 1 zero_lt_one
  obtain ⟨C, hC, hMoment⟩ := response_dilated_centered_square_moment (c := c) S N
  let D := 2 / Real.sqrt c.hbar
  let K := (c.hbar^2)⁻¹ + C*D
  let A := (η^N)⁻¹ * C₀ * K^N
  have hD : 0 ≤ D := by dsimp [D]; positivity
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hL.eventually (eventually_ge_atTop A), hGraph, hCenter,
    hWeights (2*N+2) (1/2) (by norm_num),
    hWeights 3 (1/2) (by norm_num)] with n hn hAbsorb hJoint hGap hHigh hLow
  let l := L n
  have hl : 1 ≤ l := hn
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hGraphs (p : ℝ) (hp : p ∈ Icc (0 : ℝ) (2 * (N : ℝ))) :
      (S.fock c.hbar).energy.graphBound p (v n) (C₀*l * (1 : ℝ)^p) := by
    obtain ⟨y, hy, hyNorm⟩ := hJoint
    obtain ⟨q, hq, hqNorm⟩ := free_of_joint_graph S c.quantum (2*N) hy
    have hp' : p ≤ ((2*N : ℕ) : ℝ) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp.2
    obtain ⟨z, hz, hzNorm⟩ := powerMono (S.energyScale c.quantum).nonnegative hp' hq
    refine ⟨z, hz, ?_⟩
    simpa only [Real.one_rpow, mul_one, Real.rpow_one] using hzNorm.trans (hqNorm.trans hyNorm)
  obtain ⟨hFirst, hSecond, hLinear, hLinearNorm⟩ :=
    softSquare_linear_weight c (2*N) (hf n) hHigh.1
  have hW : normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (f n))) ≤
      D*l^(1/2 : ℝ) := hLinearNorm.trans (mul_le_mul_of_nonneg_left hHigh.2 hD)
  have hDiagonal : (l^2)⁻¹ ≤ l^(-1/2 : ℝ) := by
    rw [← Real.rpow_natCast l, ← Real.rpow_neg hl₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hLinearPrice : l⁻¹*C*(D*l^(1/2 : ℝ)) = C*D*l^(-1/2 : ℝ) := by
    rw [← Real.rpow_neg_one l]
    calc
      _ = C*D*(l^(-(1 : ℝ))*l^(1/2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
  let fCut (i : ℕ) := (returnLabelCut i).indicator (f n)
  have hCutAmp (i : ℕ) : Amplitude (fCut i) :=
    amplitude_indicator (hf n) (returnLabelCut_measurable i)
  have hMoving : Tendsto (fun i => S.displacement (l • fCut i) (v n)) atTop
      (𝓝 (S.displacement (l • f n) (v n))) := by
    apply S.displacement_tendsto (fun i => amplitude_smul (l : ℂ) (hCutAmp i))
      (amplitude_smul (l : ℂ) (hf n))
    have hScalar (i : ℕ) := ampLp_smul (l : ℂ) (hCutAmp i)
    simpa only [hScalar, ampLp_smul (l : ℂ) (hf n)] using
      (returnLabelCut_tendsto (hf n)).const_smul (l : ℂ)
  have hLim := ((responseSquareCut S J).continuous.tendsto _).comp
    (((S.scaling l).continuous.tendsto _).comp hMoving) |>.norm
  have hTail : ‖responseSquareCut S J (S.scaling l (S.displacement (l • f n) (v n)))‖ ≤
      A*l*(l^(-1/2 : ℝ))^N := by
    apply le_of_tendsto hLim
    refine Eventually.of_forall fun i => ?_
    have hU := returnLabelCut_measurable i
    have hF₂ : Amplitude (weightAmp (fun k => ‖k‖^(2 : ℕ)) (fCut i)) := by
      simpa only [fCut, weightAmp_indicator] using amplitude_indicator hSecond hU
    let W := normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (fCut i)))
    have hFL : weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (fCut i)) =
        (returnLabelCut i).indicator
          (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (f n))) := by
      simp only [responseSquareLinearLabel, fCut, weightAmp_indicator, smul_amp_indicator]
    have hLinAmp : Amplitude (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel (fCut i))) := by
      rw [hFL]
      exact amplitude_indicator hLinear hU
    have hNormCut : W ≤ D*l^(1/2 : ℝ) := by
      dsimp only [W]
      rw [hFL]
      exact (amp_indicator_norm_le hLinear hU).trans hW
    have hW₀ : 0 ≤ W := Real.sqrt_nonneg _
    obtain ⟨z, hz, hzn⟩ := hMoment hl₀ (le_refl (1 : ℝ)) (hCutAmp i) hF₂
      (softSquare_cut_weight c (hf n) hLow.1 i) hLinAmp (mul_nonneg hC₀ hl₀.le) hGraphs
    have hGapCut : responseCoherentSquareCenter (fCut i) + η ≤ J :=
      (add_le_add (softSquare_cut_center hFirst i) (le_refl η)).trans hGap
    have hBound : (l^2)⁻¹ * (c.hbar^2)⁻¹ + l⁻¹*C*W ≤ K*l^(-1/2 : ℝ) := by
      dsimp only [K]
      rw [add_mul]
      apply add_le_add
      · rw [mul_comm (c.hbar^2)⁻¹]
        exact mul_le_mul_of_nonneg_right hDiagonal (by positivity)
      · rw [← hLinearPrice]
        exact mul_le_mul_of_nonneg_left hNormCut (by positivity)
    have hMomentBound : ‖z‖ ≤ C₀*l*(K*l^(-1/2 : ℝ))^N := by
      simp only [one_pow, Real.one_rpow, mul_one] at hzn
      exact hzn.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hBound N) (mul_nonneg hC₀ hl₀.le))
    change ‖responseSquareCut S J (S.scaling l (S.displacement (l • fCut i) (v n)))‖ ≤ _
    refine (response_square_gap_bound S hη hGapCut N hz).trans
      ((mul_le_mul_of_nonneg_left hMomentBound (by positivity)).trans_eq ?_)
    dsimp only [A]
    rw [mul_pow]
    ring
  refine hTail.trans ?_
  change A*l*(l^(-1/2 : ℝ))^N ≤ l^(-a)
  rw [← Real.rpow_natCast (l^(-1/2 : ℝ)) N, ← Real.rpow_mul hl₀.le]
  calc
    _ ≤ l^2 * l^((-1/2 : ℝ)*(N : ℝ)) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAbsorb hl₀.le) (by positivity)
    _ = l^(2 + (-1/2 : ℝ)*(N : ℝ)) := by
      rw [← Real.rpow_natCast l, ← Real.rpow_add hl₀]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith)

end QG.Scalar.Dynamics.Einstein
