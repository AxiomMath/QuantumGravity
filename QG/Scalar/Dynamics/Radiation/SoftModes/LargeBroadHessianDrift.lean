import QG.Scalar.Dynamics.Radiation.SoftModes.BroadHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadDerivative
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWeylCovariance

/-! Differentiation and exact transport of displacements from the Hessian identity. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

/-- A displacement whose velocity is a Hessian direction has the generator
commutator as its derivative on the joint core. -/
theorem BroadHessian.derivative {A : EndJ} {f : ℝ → Amp} {g : Amp} {a s : ℝ}
    (h : BroadHessian c (f s) g A) (hf : ∀ b, Amplitude (f b))
    (hw : ∀ b m, Amplitude (weightAmp (labelWeight m) (f b)))
    (hd : HasDerivAt (fun b => ampLp (f b)) (ampLp (a • g)) s)
    (hdw : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b)))
      (ampLp (weightAmp (labelWeight 1) (a • g))) s)
    (v : CoreJ) : ∃ w : CoreJ, completedSectors.displacement (f s) v.1 = w.1 ∧
      HasDerivAt (fun b => completedSectors.displacement (f b) v.1)
        ((Complex.I * (a : ℂ)) •
          ((A w).1 - completedSectors.displacement (f s) (A v).1)) s := by
  obtain ⟨D, hD⟩ := broad_joint_drift c (hf s) (hw s)
  obtain ⟨R, hLine, hShift⟩ := h
  refine ⟨D v, (hD v).symm, ?_⟩
  have hVelocity := hLine.smul a
  obtain ⟨X, hX, hStone⟩ := hVelocity.action
  have hWeight (b : ℝ) : Amplitude (weightAmp (labelWeight 1) (f b - f s)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hw b 1) (hw s 1)
  have hWeightedDeriv : HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b - f s)))
      (ampLp (weightAmp (labelWeight 1) (a • g))) s := by
    simpa only [weightAmp_sub, ampLp_sub (hw _ 1) (hw s 1)] using
      hdw.sub_const (ampLp (weightAmp (labelWeight 1) (f s)))
  have hFree := movingCorePower_graph (completedSectors.fock c.hbar).energy 1
    (newtonJointToFree completedSectors c v)
  rw [Nat.cast_one] at hFree
  have hMove := broad_displacement_derivative completedSectors c.quantum hf
    hVelocity.amplitude (hVelocity.weighted 1) hd hWeight hWeightedDeriv
    (hasDerivAt_const s v.1) hFree hX (hStone v)
  have hComm : (A (D v)).1 - completedSectors.displacement (f s) (A v).1 =
      completedSectors.displacement (f s) ((R v).1 + ((pairAmp (f s) g).im : ℂ) • v.1) := by
    have hAt := congrArg (fun T : EndJ => (T v).1) (hShift D hD)
    change (A (D v)).1 = (D ((A + R + ((pairAmp (f s) g).im : ℂ) • 1) v)).1 at hAt
    rw [hAt, hD]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_add, Submodule.coe_smul, add_assoc, map_add, add_sub_cancel_left]
  have hPair : (pairAmp (f s) (a • g)).im = a * (pairAmp (f s) g).im := by
    simp only [← Complex.coe_smul, pair_smul_right, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  have hSlope : (((a : ℂ) • R) v).1 + (pairAmp (f s) (a • g)).im • v.1 =
      (a : ℂ) • ((R v).1 + ((pairAmp (f s) g).im : ℂ) • v.1) := by
    rw [hPair, ← Complex.coe_smul, Complex.ofReal_mul]
    simp only [LinearMap.smul_apply, Submodule.coe_smul, smul_add, smul_smul]
  simpa only [hComm, zero_add, hSlope, smul_smul, map_smul] using hMove

/-- A displacement with Hessian velocity at every time is transported by
the joint evolution on the entire signed interval. -/
theorem broad_hessian_covariance {A : ℝ → EndJ} {t a : ℝ}
    {V : ℝ → ℝ → Unitary completedHilbert completedHilbert} {f : ℝ → Amp}
    (hId : ∀ r v, V r r v = v)
    (hCompose : ∀ r s t v, V s t (V r s v) = V r t v)
    (hDer : ∀ r s, s ∈ uIcc 0 t → ∀ v : CoreJ, ∃ w : CoreJ,
      V r s v.1 = w.1 ∧ HasDerivAt (fun q => V r q v.1) ((Complex.I * (a : ℂ)) • (A s w).1) s)
    (hf : ∀ b, Amplitude (f b))
    (hw : ∀ b m, Amplitude (weightAmp (labelWeight m) (f b)))
    (h : ∀ s ∈ uIcc 0 t, ∃ g : Amp, BroadHessian c (f s) g (A s) ∧
      HasDerivAt (fun b => ampLp (f b)) (ampLp (a • g)) s ∧
      HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (f b)))
        (ampLp (weightAmp (labelWeight 1) (a • g))) s)
    (v : completedHilbert.E) :
    completedSectors.displacement (f t) (V 0 t v) =
      V 0 t (completedSectors.displacement (f 0) v) := by
  refine broad_weyl_covariance (completedSectors.joint_nonnegative c.quantum zero_le_one)
    hId hCompose hDer (fun b => completedSectors.displacement (f b)) ?_ v
  intro s hs u
  obtain ⟨g, hHessian, hd, hdw⟩ := h s hs
  exact hHessian.derivative hf hw hd hdw u

end QG.Scalar.Dynamics.Radiation
