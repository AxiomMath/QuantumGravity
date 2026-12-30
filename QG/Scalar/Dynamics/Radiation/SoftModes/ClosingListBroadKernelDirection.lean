import QG.Scalar.Dynamics.Radiation.SoftModes.BroadKernelDirection
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadShellContinuous

/-! Bounds and continuity for the signed direction of a fixed quadratic shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private broad_velocity_annular_weight from QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private dilate_sub_amp from QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocitySub
open private bare_norm_le_weighted weighted_amp_smul from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- The direction costs one annular centre norm and one full input norm. -/
theorem broad_kernel_direction_bound (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (0 : ℝ), ∀ {l : ℝ} (hl : 1 ≤ l) (i : ℕ) {f x : Amp}
      (hf : Amplitude f) (hx : Amplitude x),
        let g := broadKernelDirection C w i hl hf hx
        let d := normAmp (idealColourLocalCenter w i (dilate l (l • f)))
        let s := idealColourCutRadius w i
        let u := wickVertexDyadicStageLength (w.J i)
        Amplitude g ∧ (∀ m, Amplitude (weightAmp (labelWeight m) g)) ∧
          normAmp g ≤ (K * u^122 / s * d) * normAmp x := by
  obtain ⟨K, hK, hPrice⟩ := idealColourVelocityPolar_shell_norm C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  refine ⟨2*c.hbar*K, by positivity [c.quantum], ?_⟩
  intro l hl i f x hf hx g d s u
  have hl₀ := zero_lt_one.trans_le hl
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 0 ≤ u := zero_le_one.trans (idealColourCut_stage w i).1
  let hX := dilate_valid hl₀ (line_valid hf l)
  let hY := dilate_valid hl₀ hx
  let b := idealColourVelocityPolar completedSectors c (newtonCubicBlock C w i) hX hY
  have hb : Amplitude b := idealColourVelocityPolar_amplitude completedSectors c _ hX hY
  have hSupport : ∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w i → b k = 0 :=
    (idealColourVelocityPolar_shell_local C (ramp c) (profile c) (profile_edges c).1
      (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
      (newton_cubic_contacts C w i) hX hY).1
  have hbScaled : Amplitude ((-2*c.hbar) • b) := line_valid hb _
  have hScaledSupport : ∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w i →
      ((-2*c.hbar) • b) k = 0 := by
    filter_upwards [hSupport] with k hk hOut
    rw [Pi.smul_apply, hk hOut, smul_zero]
  refine ⟨dilate_valid (inv_pos.mpr hl₀) hbScaled,
    fun m => (broad_velocity_annular_weight w i m hl₀ hbScaled hScaledSupport).2.1, ?_⟩
  have hLocal : normAmp (idealColourLocalCenter w i (dilate l x)) ≤ normAmp x := by
    rw [← normAmp_dilate hl₀ x]
    apply normAmp_le_of_component_le (idealColourLocalCenter_amplitude w i hY).1 hY
    intro k j
    by_cases hk : k ∈ idealColourLocalRegion w i <;> simp [idealColourLocalCenter, hk]
  have hBound : normAmp b ≤ (K*u^122/s*d) * normAmp (idealColourLocalCenter w i (dilate l x)) :=
    hPrice i (newtonCubicContact C w i) (newton_cubic_contacts C w i) hX hY
  have hFactor : 0 ≤ K*u^122/s*d := by
    exact mul_nonneg (div_nonneg (mul_nonneg hK (pow_nonneg hu _)) hs.le) (Real.sqrt_nonneg _)
  have hScalar : |-2*c.hbar| = 2*c.hbar := by
    rw [neg_mul, abs_neg, abs_of_nonneg (by positivity [c.quantum])]
  change normAmp (dilate l⁻¹ ((-2*c.hbar) • b)) ≤ _
  rw [normAmp_dilate (inv_pos.mpr hl₀), normAmp_real_smul _ hb, hScalar]
  calc
    _ ≤ (2*c.hbar) * ((K*u^122/s*d) * normAmp x) :=
      mul_le_mul_of_nonneg_left (hBound.trans (mul_le_mul_of_nonneg_left hLocal hFactor))
        (by positivity [c.quantum])
    _ = _ := by ring

/-- At fixed scale and shell, the direction is continuous in every label norm. -/
theorem broad_kernel_direction_continuous (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {l : ℝ} (hl : 1 ≤ l) (i : ℕ) {I : Set ℝ} {f x : ℝ → Amp}
    (hf : ∀ s, Amplitude (f s)) (hx : ∀ s, Amplitude (x s))
    (hf' : ContinuousOn (fun s => ampLp (f s)) I)
    (hx' : ContinuousOn (fun s => ampLp (x s)) I) :
    let g := fun s => broadKernelDirection C w i hl (hf s) (hx s)
    ContinuousOn (fun s => ampLp (g s)) I ∧
      ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (g s))) I := by
  intro g
  have hl₀ := zero_lt_one.trans_le hl
  let p (s : ℝ) := f s + l⁻¹ • x s
  let q (s : ℝ) := f s - l⁻¹ • x s
  let hp (s : ℝ) : Amplitude (p s) := amplitude_add (hf s) (line_valid (hx s) l⁻¹)
  let hq (s : ℝ) : Amplitude (q s) := amplitude_sub (hf s) (line_valid (hx s) l⁻¹)
  have hxScaled : ContinuousOn (fun s => ampLp (l⁻¹ • x s)) I :=
    (hx'.const_smul ((l⁻¹ : ℝ) : ℂ)).congr
      (fun s _ => ampLp_smul ((l⁻¹ : ℝ) : ℂ) (hx s))
  have hp' : ContinuousOn (fun s => ampLp (p s)) I :=
    (hf'.add hxScaled).congr (fun s _ => ampLp_add (hf s) (line_valid (hx s) l⁻¹))
  have hq' : ContinuousOn (fun s => ampLp (q s)) I :=
    (hf'.sub hxScaled).congr (fun s _ => ampLp_sub (hf s) (line_valid (hx s) l⁻¹))
  let V (s : ℝ) := newtonCubicVelocity C w i hl (hp s)
  let W (s : ℝ) := newtonCubicVelocity C w i hl (hq s)
  let a : ℂ := ((-2*c.hbar : ℝ) : ℂ) * (1/4)
  have hDiff (s : ℝ) : g s = a • (V s - W s) := by
    let A := newtonCubicBlock C w i
    let hX := dilate_valid hl₀ (line_valid (hf s) l)
    let hY := dilate_valid hl₀ (hx s)
    have hpEq : dilate l (l • p s) = dilate l (l • f s) + dilate l (x s) := by
      dsimp only [p]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hl₀.ne', one_smul, dilate_add_amp]
    have hqEq : dilate l (l • q s) = dilate l (l • f s) - dilate l (x s) := by
      dsimp only [q]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hl₀.ne', one_smul, dilate_sub_amp]
    have hVelEq {f₁ f₂ : Amp} (h₁ : Amplitude f₁) (h₂ : Amplitude f₂) (he : f₁ = f₂) :
        idealColourVelocity completedSectors c A h₁ = idealColourVelocity completedSectors c A h₂ := by
      subst f₂
      rfl
    have hPlus := hVelEq (amplitude_add hX hY) (dilate_valid hl₀ (line_valid (hp s) l)) hpEq.symm
    have hMinus := hVelEq (amplitude_sub hX hY) (dilate_valid hl₀ (line_valid (hq s) l)) hqEq.symm
    change dilate l⁻¹ ((-2*c.hbar) • idealColourVelocityPolar completedSectors c A hX hY) = _
    rw [idealColourVelocityPolar, ← Complex.coe_smul, smul_smul, hPlus, hMinus,
      dilate_smul_amp, dilate_sub_amp]
    rfl
  obtain ⟨_, _, hVel⟩ := broad_velocity_weight C w
  have hV (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (V s)) :=
    (hVel hl i m (hp s)).2.1
  have hW (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (W s)) :=
    (hVel hl i m (hq s)).2.1
  have hCont (m : ℕ) : ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (g s))) I := by
    have hEq (s : ℝ) : ampLp (weightAmp (labelWeight m) (g s)) =
        a • (ampLp (weightAmp (labelWeight m) (V s)) - ampLp (weightAmp (labelWeight m) (W s))) := by
      rw [hDiff, weighted_amp_smul, weightAmp_sub, ampLp_smul _ (amplitude_sub (hV s m) (hW s m)),
        ampLp_sub (hV s m) (hW s m)]
    have hSub := ((broad_shell_continuous C w hl i hp hp').2 m).sub
      ((broad_shell_continuous C w hl i hq hq').2 m)
    exact (hSub.const_smul a).congr (fun s _ => hEq s)
  obtain ⟨_, _, hBound⟩ := broad_kernel_direction_bound C w
  have hg (s : ℝ) : Amplitude (g s) := (hBound hl i (hf s) (hx s)).1
  have hgW (s : ℝ) : Amplitude (weightAmp (labelWeight 0) (g s)) :=
    (hBound hl i (hf s) (hx s)).2.1 0
  refine ⟨?_, hCont⟩
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp (hCont 0 t ht).tendsto)
  intro s
  have hBare := amplitude_sub (hg s) (hg t)
  have hWeighted : Amplitude (weightAmp (labelWeight 0) (g s - g t)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hgW s) (hgW t)
  rw [dist_eq_norm, dist_eq_norm, ← ampLp_sub (hg s) (hg t), ← ampLp_sub (hgW s) (hgW t),
    ampLp_norm hBare, ampLp_norm (amplitude_sub (hgW s) (hgW t)), ← weightAmp_sub]
  exact bare_norm_le_weighted hBare 0 hWeighted

end QG.Scalar.Dynamics.Radiation
