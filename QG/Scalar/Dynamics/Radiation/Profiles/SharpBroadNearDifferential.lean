import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadDifferentialAlgebra
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadChargeDifferential
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadShellContinuous

/-! The near-shell Hamiltonian differential along a continuous amplitude path. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- The ordered near-shell Hessian is a symmetric real differential when
its quadratic shell direction is supplied as a symmetric differential. -/
theorem broad_near_differential (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a l : ℝ} (hδ : 0 < δ) (ha : 0 < a) (j i : ℕ) (hl : 1 ≤ l)
    {I : Set ℝ} {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hc : ContinuousOn (fun s => ampLp (f s)) I)
    (hK : BroadDifferential I (fun s v => broadKernelDirection C w i hl (hf s) v.2)) :
    BroadDifferential I (fun s => broadNearHessian C w δ a j hl (hf s) i) := by
  let d := idealColourCutRadius w i
  let u := w.J i
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x (s : ℝ) := newtonProfileCentre c l (r j) (1/d) (f s)
  let z (s : ℝ) := newtonProfileCentre c l (r j) (u^32/d) (f s)
  let α (s : ℝ) := newtonCubicScalar C w i l (f s)/l^2
  let A := broadChargeDirection c l (r j) (1/d)
  let B := broadChargeDirection c l (r j) (u^32/d)
  let p (s : ℝ) := A ⟨f s,hf s⟩
  let q (s : ℝ) := B ⟨f s,hf s⟩
  let V (s : ℝ) := newtonCubicVelocity C w i hl (hf s)
  have hA : BroadDifferential I (fun _ => A) := broad_charge_differential c l (r j) (1/d) I
  have hB : BroadDifferential I (fun _ => B) := broad_charge_differential c l (r j) (u^32/d) I
  have hp : BroadSmoothCurve I p := hA.curve (fun s => ⟨f s,hf s⟩) hc
  have hq : BroadSmoothCurve I q := hB.curve (fun s => ⟨f s,hf s⟩) hc
  have hx : ContinuousOn x I := (broad_charge_continuous c l (r j) (1/d) hf hc).1
  have hz : ContinuousOn z I := (broad_charge_continuous c l (r j) (u^32/d) hf hc).1
  have hu : 2 ≤ u := le_trans (by norm_num) (w.stage i).1
  obtain ⟨hχ,hψ⟩ := newtonColourFactor_smooth hδ ha hu
  have hχVal : ContinuousOn (fun s => χ (x s)) I := hχ.continuous.comp_continuousOn hx
  have hψVal : ContinuousOn (fun s => ψ (z s)) I := hψ.continuous.comp_continuousOn hz
  have hχDeriv : ContinuousOn (fun s => deriv χ (x s)) I :=
    (hχ.continuous_deriv (by simp)).comp_continuousOn hx
  have hψDeriv : ContinuousOn (fun s => deriv ψ (z s)) I :=
    (hψ.continuous_deriv (by simp)).comp_continuousOn hz
  have hχSecond : ContinuousOn (fun s => iteratedDeriv 2 χ (x s)/2) I :=
    ((hχ.continuous_iteratedDeriv 2 (by simp)).comp_continuousOn hx).div_const 2
  have hψSecond : ContinuousOn (fun s => iteratedDeriv 2 ψ (z s)/2) I :=
    ((hψ.continuous_iteratedDeriv 2 (by simp)).comp_continuousOn hz).div_const 2
  have hFirst : BroadSmoothCurve I (fun s => broadProfileDirection χ ψ (x s) (z s) (p s) (q s)) :=
    (hq.smul (hχVal.mul hψDeriv)).add (hp.smul (hχDeriv.mul hψVal))
  have hχFactor : BroadDifferential I (fun s => broadFactorHessian χ (x s) (p s) A) :=
    (hA.smul hχDeriv).add ((hp.product hp).smul hχSecond)
  have hψFactor : BroadDifferential I (fun s => broadFactorHessian ψ (z s) (q s) B) :=
    (hB.smul hψDeriv).add ((hq.product hq).smul hψSecond)
  have hProfile : BroadDifferential I
      (fun s => broadProfileHessian χ ψ (x s) (z s) (p s) (q s) A B) :=
    ((hψFactor.smul hχVal).add ((hp.product hq).smul (hχDeriv.mul hψDeriv))).add
      (hχFactor.smul hψVal)
  obtain ⟨hScalar,hVel⟩ := broad_shell_continuous C w hl i hf hc
  obtain ⟨_,_,hWeight⟩ := broad_velocity_weight C w
  have hValid (s : ℝ) : Amplitude (V s) := (hWeight hl i 0 (hf s)).1
  have hWeighted (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (V s)) :=
    (hWeight hl i m (hf s)).2.1
  have hBare : ContinuousOn (fun s => ampLp (V s)) I := by
    intro s hs
    apply (ampLp_tendsto hValid (hValid s)).mpr
    have hT := (ampLp_tendsto (fun r => hWeighted r 0) (hWeighted s 0)).mp ((hVel 0 s hs).tendsto)
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) ?_ hT
    intro r
    have hDiff : Amplitude (weightAmp (labelWeight 0) (V r - V s)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hWeighted r 0) (hWeighted s 0)
    rw [← weightAmp_sub]
    exact bare_norm_le_weighted (amplitude_sub (hValid r) (hValid s)) 0 hDiff
  have hV : BroadSmoothCurve I V := ⟨fun s _ => hValid s,fun s _ => hWeighted s,hBare,hVel⟩
  have hLine := hV.smul (continuousOn_const : ContinuousOn (fun _ : ℝ => -c.hbar/l) I)
  have hφ := hχVal.mul hψVal
  have hα : ContinuousOn α I := hScalar.div_const _
  exact ((hK.smul (hφ.pow 2)).add (((hFirst.product hLine).add (hLine.product hFirst)).smul hφ)).add
    (((hFirst.product hFirst).add (hProfile.smul (hφ.const_mul 2))).smul hα)

end QG.Scalar.Dynamics.Radiation
