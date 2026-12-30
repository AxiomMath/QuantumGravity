import QG.Scalar.Fields.Newton.Cubic.NewtonCubicScalar
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocitySub
import QG.Scalar.Dynamics.Radiation.Counting.PulseJetStep
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity

/-! Continuity of the translated scalar and weighted velocity at a fixed shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_edges)
open private colourSymbol_sub_norm from QG.Scalar.Fields.Newton.Cubic.NewtonCubicScalar
open private dilate_sub_amp from QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocitySub
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private broad_velocity_annular_weight from QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- At fixed scale and shell, ordinary amplitude continuity controls the
scalar and the comoving velocity in each weighted amplitude norm. -/
theorem broad_shell_continuous {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) {L : ℝ} (hL : 1 ≤ L) (i : ℕ)
    {I : Set ℝ} {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hc : ContinuousOn (fun s => ampLp (f s)) I) :
    ContinuousOn (fun s => newtonCubicScalar C w i L (f s)) I ∧
      ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m)
        (newtonCubicVelocity C w i hL (hf s)))) I := by
  let A := newtonCubicBlock C w i
  let X (s : ℝ) := dilate L (L • f s)
  have hL₀ := zero_lt_one.trans_le hL
  have hX (s : ℝ) : Amplitude (X s) := dilate_valid hL₀ (line_valid (hf s) L)
  have hNorm (a : Amp) (ha : Amplitude a) :
      normAmp (dilate L (L • a)) = L * ‖ampLp a‖ := by
    rw [normAmp_dilate hL₀, normAmp_real_smul L ha, abs_of_pos hL₀, ampLp_norm ha]
  have hNX : ContinuousOn (fun s => normAmp (X s)) I := by
    simpa only [X, hNorm _ (hf _)] using hc.norm.const_mul L
  have hDiff (t : ℝ) (ht : t ∈ I) :
      Tendsto (fun s => normAmp (X s - X t)) (𝓝[I] t) (𝓝 0) := by
    have hSub (s : ℝ) : X s - X t = dilate L (L • (f s - f t)) := by
      change dilate L (L • f s) - dilate L (L • f t) = _
      rw [smul_sub, dilate_sub_amp]
    simpa only [hSub, hNorm _ (amplitude_sub (hf _) (hf t)), ampLp_sub (hf _) (hf t),
      ← dist_eq_norm, mul_zero] using
      (tendsto_iff_dist_tendsto_zero.mp (hc t ht).tendsto).const_mul L
  obtain ⟨_, _, bands⟩ := newton_cubic_bands C w
  have hA : IsSelfAdjoint A := (bands i).2.1
  constructor
  · intro t ht
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hCoeff : ContinuousWithinAt (fun s =>
        2*‖A‖*(normAmp (X s) + normAmp (X t))^2) I t :=
      continuousWithinAt_const.mul (((hNX t ht).add continuousWithinAt_const).pow 2)
    refine squeeze_zero (fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero] using hCoeff.tendsto.mul (hDiff t ht))
    intro s
    rw [Real.dist_eq]
    exact colourSymbol_sub_norm completedSectors hA (hX s) (hX t)
  · intro m
    let b (s : ℝ) := idealColourVelocity completedSectors c A (hX s)
    have hb (s : ℝ) : Amplitude (b s) := idealColourVelocity_amplitude completedSectors c A (hX s)
    have hSupport (s : ℝ) : ∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w i → b s k = 0 :=
      (idealColourVelocity_shell_local C (ramp c) (profile c) (profile_edges c).1
        (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
        (newton_cubic_contacts C w i) (hX s)).1
    let g (s : ℝ) := weightAmp (labelWeight m) (newtonCubicVelocity C w i hL (hf s))
    have hg (s : ℝ) : Amplitude (g s) :=
      (broad_velocity_annular_weight w i m hL₀ (hb s) (hSupport s)).2.1
    let r := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    let K := (1+6*L/r)^m*(2+24*u*(r/L))
    have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w i)
    have hu : 0 ≤ u := zero_le_one.trans (idealColourCut_stage w i).1
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    change ContinuousOn (fun s => ampLp (g s)) I
    intro t ht
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hCoeff : ContinuousWithinAt (fun s =>
        (K*((3/c.hbar)*‖A‖))*(normAmp (X s) + normAmp (X t))) I t :=
      continuousWithinAt_const.mul ((hNX t ht).add continuousWithinAt_const)
    refine squeeze_zero (fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero] using hCoeff.tendsto.mul (hDiff t ht))
    intro s
    have hSupp : ∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w i → (b s - b t) k = 0 := by
      filter_upwards [hSupport s, hSupport t] with k hs ht hk
      rw [Pi.sub_apply, hs hk, ht hk, sub_zero]
    have hBound := (broad_velocity_annular_weight w i m hL₀ (amplitude_sub (hb s) (hb t))
      hSupp).2.2
    have hEq : weightAmp (labelWeight m) (dilate L⁻¹ (b s - b t)) = g s - g t := by
      rw [dilate_sub_amp, weightAmp_sub]
      rfl
    rw [hEq] at hBound
    rw [dist_eq_norm, ← ampLp_sub (hg s) (hg t), ampLp_norm (amplitude_sub (hg s) (hg t))]
    calc
      _ ≤ K * normAmp (b s - b t) := hBound
      _ ≤ K * (((3/c.hbar)*‖A‖) * (normAmp (X s) + normAmp (X t)) * normAmp (X s - X t)) :=
        mul_le_mul_of_nonneg_left (idealColourVelocity_sub completedSectors c A le_rfl (hX s) (hX t)) hK
      _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
