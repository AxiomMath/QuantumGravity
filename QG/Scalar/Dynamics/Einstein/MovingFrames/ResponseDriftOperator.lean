import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftPolar
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddleScreen

/-! A bounded bilinear representation of the exact kick drift. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private ampLp_real_smul weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- At any fixed output order the exact drift is the diagonal of an
ambient bilinear map, with a norm bound uniform over positive lengths. -/
theorem response_drift_operator {c : Constants} (A : Shear c) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l),
      ∃ B : RealFrameAmbient →L[ℝ] RealFrameAmbient →L[ℝ] RealFrameAmbient, ‖B‖ ≤ K ∧
        ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight (m+2)) f) →
          B (ampLp (weightAmp (labelWeight (m+2)) f)) (ampLp (weightAmp (labelWeight (m+2)) f)) =
            ampLp (weightAmp (labelWeight m) (responseLargeKickCenterLabel A hl f - f)) := by
  obtain ⟨K, hK, hDrift⟩ := kick_drift_weight A m
  obtain ⟨D, hD, hW, hAdd, hSmul, hDecode⟩ := response_middle_screen (m+2)
  refine ⟨3 * K, mul_nonneg (by norm_num) hK, ?_⟩
  intro l hl
  let d (f : Amp) := responseLargeKickCenterLabel A hl f - f
  let Wt := weightAmp (labelWeight m)
  let read (f : Amp) := ampLp (Wt f)
  let Q (x : RealFrameAmbient) := read (d (D x))
  let p := QuadraticMap.polar d
  let P := QuadraticMap.polar Q
  let F (x y : RealFrameAmbient) := (1/2 : ℝ) • P x y
  have hWeight (x : RealFrameAmbient) : Amplitude (Wt (d (D x))) := (hDrift hl (hD x) (hW x).1).2.1
  have hQ (x : RealFrameAmbient) : ‖Q x‖ ≤ K * ‖x‖^2 := by
    change ‖ampLp (Wt (d (D x)))‖ ≤ _
    rw [ampLp_norm (hWeight x)]
    exact (hDrift hl (hD x) (hW x).1).2.2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hW x).2 2) hK)
  have hRead {f g : Amp} (hf : Amplitude (Wt f)) (hg : Amplitude (Wt g))
      (he : f =ᵐ[volume] g) : read f = read g :=
    ampLp_congr hf hg (he.mono fun k hk => by simp only [Wt, weightAmp, hk])
  have hPolar (x y : RealFrameAmbient) : Amplitude (Wt (p (D x) (D y))) ∧
      read (p (D x) (D y)) = P x y := by
    have hSum : d (D (x + y)) = d (D x + D y) :=
      response_drift_congr A hl (hD (x+y)) (amplitude_add (hD x) (hD y)) (hAdd x y)
    have hValid : Amplitude (Wt (d (D x + D y))) := hSum ▸ hWeight (x+y)
    have hSub := amplitude_sub hValid (hWeight x)
    constructor
    · dsimp only [p, QuadraticMap.polar, Wt]
      rw [weightAmp_sub, weightAmp_sub]
      exact amplitude_sub hSub (hWeight y)
    · dsimp only [read, p, QuadraticMap.polar, Wt, P, Q]
      rw [weightAmp_sub, weightAmp_sub, ampLp_sub hSub (hWeight y), ampLp_sub hValid (hWeight x), hSum]
  have hRay (t : ℝ) (x y z : RealFrameAmbient) : F x (t • y + z) = t • F x y + F x z := by
    have hDecodeSum := (hAdd (t • y) z).trans ((hSmul t y).add EventuallyEq.rfl)
    have hInput : Amplitude (t • D y + D z) := amplitude_add (line_valid (hD y) t) (hD z)
    have hd₁ : d (D x + D (t • y + z)) = d (D x + (t • D y + D z)) :=
      response_drift_congr A hl (amplitude_add (hD x) (hD (t • y + z)))
        (amplitude_add (hD x) hInput) (EventuallyEq.rfl.add hDecodeSum)
    have hd₂ : d (D (t • y + z)) = d (t • D y + D z) :=
      response_drift_congr A hl (hD (t • y + z)) hInput hDecodeSum
    have hChange : p (D x) (D (t • y + z)) = p (D x) (t • D y + D z) := by
      dsimp only [p, QuadraticMap.polar]
      rw [hd₁, hd₂]
    have he : p (D x) (D (t • y + z)) =ᵐ[volume] t • p (D x) (D y) + p (D x) (D z) :=
      (EventuallyEq.of_eq hChange).trans (response_drift_polar_ray A hl (hD x) (hD z) (hD y) t)
    have hy := (hPolar x y).1
    have hz := (hPolar x z).1
    have hValid : Amplitude (Wt (t • p (D x) (D y) + p (D x) (D z))) := by
      dsimp only [Wt]
      rw [weighted_amp_add, weightAmp_real_smul]
      exact amplitude_add (line_valid hy t) hz
    have hEq := hRead (hPolar x (t • y + z)).1 hValid he
    have hRight : read (t • p (D x) (D y) + p (D x) (D z)) = t • P x y + P x z := by
      dsimp only [read, Wt]
      rw [weighted_amp_add, weightAmp_real_smul, ampLp_add (line_valid hy t) hz, ampLp_real_smul hy t]
      exact congrArg₂ (fun a b : RealFrameAmbient => t • a + b) (hPolar x y).2 (hPolar x z).2
    rw [(hPolar x (t • y + z)).2, hRight] at hEq
    simp only [F, hEq, smul_add, smul_comm (1/2 : ℝ) t]
  have hRightAdd (x y z : RealFrameAmbient) : F x (y + z) = F x y + F x z := by
    simpa only [one_smul] using hRay 1 x y z
  have hRightSmul (t : ℝ) (x y : RealFrameAmbient) : F x (t • y) = t • F x y := by
    exact add_right_cancel ((hRightAdd x (t • y) y).symm.trans (hRay t x y y))
  have hComm (x y : RealFrameAmbient) : F x y = F y x :=
    congrArg (fun z : RealFrameAmbient => (1/2 : ℝ) • z) (QuadraticMap.polar_comm Q x y)
  let M := LinearMap.mk₂ ℝ F
    (fun x z y => by rw [hComm (x+z) y, hRightAdd, hComm y x, hComm y z])
    (fun t x y => by rw [hComm (t • x) y, hRightSmul, hComm y x]) hRightAdd hRightSmul
  have hUnit (x y : RealFrameAmbient) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖M x y‖ ≤ 3 * K := by
    have hxy : ‖x + y‖ ≤ 2 := (norm_add_le x y).trans_eq (by rw [hx, hy]; norm_num)
    have hxyQ := (hQ (x+y)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy 2) hK)
    have hxQ := hQ x
    have hyQ := hQ y
    simp only [hx, hy, one_pow, mul_one] at hxQ hyQ
    change ‖(1/2 : ℝ) • (Q (x + y) - Q x - Q y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    calc
      _ ≤ (1/2 : ℝ) * (‖Q (x+y)‖ + ‖Q x‖ + ‖Q y‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
          (by norm_num)
      _ ≤ _ := by linarith only [hxyQ, hxQ, hyQ]
  have hBound (x y : RealFrameAmbient) : ‖M x y‖ ≤ (3*K) * ‖x‖ * ‖y‖ := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    let u := (‖x‖⁻¹ : ℝ) • x
    let v := (‖y‖⁻¹ : ℝ) • y
    have hxR : ‖x‖ • u = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
    have hyR : ‖y‖ • v = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) _
    have he : M (‖x‖ • u) (‖y‖ • v) = ‖x‖ • ‖y‖ • M u v := by
      simp only [map_smul, LinearMap.smul_apply, smul_comm ‖y‖ ‖x‖]
    rw [hxR, hyR] at he
    rw [he, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x), Real.norm_of_nonneg (norm_nonneg y)]
    have h := hUnit u v (norm_smul_inv_norm (𝕜 := ℝ) hx) (norm_smul_inv_norm (𝕜 := ℝ) hy)
    calc
      _ ≤ ‖x‖ * (‖y‖ * (3*K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨M.mkContinuous₂ (3*K) hBound, M.mkContinuous₂_norm_le (mul_nonneg (by norm_num) hK) hBound, ?_⟩
  intro f hf hfW
  let x := ampLp (weightAmp (labelWeight (m+2)) f)
  have he : D x =ᵐ[volume] f := hDecode hfW
  have hd : d (D x) = d f := response_drift_congr A hl (hD x) hf he
  have hDiag : p (D x) (D x) =ᵐ[volume] (2 : ℝ) • d f := by
    rw [← hd]
    exact response_drift_polar_diagonal A hl (hD x)
  have hValid : Amplitude (Wt (d f)) := (hDrift hl hf hfW).2.1
  have hValid₂ : Amplitude (Wt ((2 : ℝ) • d f)) := by
    dsimp only [Wt]
    rw [weightAmp_real_smul]
    exact line_valid hValid 2
  change (1/2 : ℝ) • P x x = read (d f)
  rw [← (hPolar x x).2, hRead (hPolar x x).1 hValid₂ hDiag]
  dsimp only [read, Wt]
  rw [weightAmp_real_smul, ampLp_real_smul hValid 2, smul_smul]
  norm_num [Wt]

end QG.Scalar.Dynamics.Einstein
