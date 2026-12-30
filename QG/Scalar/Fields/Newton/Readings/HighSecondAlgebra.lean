import QG.Scalar.Fields.Newton.Readings.HighSecond
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSandwich
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Diagonal second derivatives of the physical scalars and their ordered
quadratic coefficients on the joint core. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private pairAmp_im_real_smul_right
  from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadHessian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants}
local notation "EndJ[" c "]" =>
  Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1))

private theorem hessian_pair_add {v g k : Amp} {D Q : EndJ[c]} (hv : Amplitude v)
    (hg : BroadHessian c v g D) (hk : BroadHessian c v k Q) :
    2 * (pairAmp v (g + k)).im = 2 * (pairAmp v g).im + 2 * (pairAmp v k).im := by
  rw [pair_add_right hg.choose_spec.1.amplitude hk.choose_spec.1.amplitude hv,
    Complex.add_im, mul_add]

private theorem hessian_pair_smul (a : ℝ) (v g : Amp) :
    2 * (pairAmp v (a • g)).im = a * (2 * (pairAmp v g).im) := by
  rw [pairAmp_im_real_smul_right]
  ring

private theorem hessian_pair_product {v p q : Amp}
    (hv : Amplitude v) (hp : Amplitude p) (hq : Amplitude q) :
    2 * (pairAmp v ((2 * (pairAmp v p).im) • q + (2 * (pairAmp v q).im) • p)).im =
      2 * (2 * (pairAmp v p).im) * (2 * (pairAmp v q).im) := by
  rw [pair_add_right (line_valid hq _) (line_valid hp _) hv, Complex.add_im,
    pairAmp_im_real_smul_right, pairAmp_im_real_smul_right]
  ring

private theorem scalar_sandwich_second {f g : ℝ → ℝ} {p q P Q : ℝ}
    (hf : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ f r)
    (hg : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ g r)
    (hfp : HasDerivAt f p 0) (hgq : HasDerivAt g q 0)
    (hfP : HasDerivAt (deriv f) P 0) (hgQ : HasDerivAt (deriv g) Q 0) :
    HasDerivAt (deriv (fun r => (f r)^2 * g r))
      ((f 0)^2 * Q + f 0 * (2*p*q + 2*q*p) + g 0 * (2*p*p + 2*f 0*P)) 0 := by
  have hEq : deriv (fun r => (f r)^2 * g r) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => (f r)^2 * deriv g r + 2 * f r * g r * deriv f r) := by
    filter_upwards [hf, hg] with r hfr hgr
    change deriv (fun t => (f ^ 2) t * g t) r = _
    rw [((hfr.hasDerivAt.pow 2).fun_mul hgr.hasDerivAt).deriv]
    simp only [Pi.pow_apply]
    ring
  have h := ((hfp.pow 2).fun_mul hgQ).fun_add
    (((hfp.const_mul 2).fun_mul hgq).fun_mul hfP)
  apply HasDerivAt.congr_of_eventuallyEq _ hEq
  convert h using 1
  simp only [Pi.pow_apply, hfp.deriv, hgq.deriv]
  ring

namespace HighSecond

variable {x : Amp} {a b : Amp → ℝ} {B D W Q : EndJ[c]}

theorem const (c : Constants) (x : Amp) (k : ℝ) :
    HighSecond c x (fun _ => k) 0 := by
  intro v _ _
  refine ⟨.of_forall (fun _ => differentiableAt_const _), 0, BroadHessian.zero c v, ?_⟩
  simpa [pairAmp] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))

theorem add (ha : HighSecond c x a D) (hb : HighSecond c x b Q) :
    HighSecond c x (fun y => a y + b y) (D + Q) := by
  intro v hv hw
  obtain ⟨haDiff, g, hg, haSecond⟩ := ha v hv hw
  obtain ⟨hbDiff, k, hk, hbSecond⟩ := hb v hv hw
  refine ⟨(haDiff.and hbDiff).mono (fun _ h => h.1.add h.2), g + k, hg.add hv hk, ?_⟩
  rw [hessian_pair_add hv hg hk]
  apply (haSecond.fun_add hbSecond).congr_of_eventuallyEq
  filter_upwards [haDiff, hbDiff] with r hr hs
  exact deriv_fun_add hr hs

theorem smul (ha : HighSecond c x a D) (k : ℝ) :
    HighSecond c x (fun y => k * a y) ((k : ℂ) • D) := by
  intro v hv hw
  obtain ⟨haDiff, g, hg, haSecond⟩ := ha v hv hw
  refine ⟨haDiff.mono (fun _ h => (differentiableAt_const k).mul h), k • g, hg.smul k, ?_⟩
  rw [hessian_pair_smul]
  apply (haSecond.const_mul k).congr_of_eventuallyEq
  filter_upwards [haDiff] with r hr
  exact deriv_const_mul k hr

/-- The scalar may be replaced by one with the same germ on every weighted
real label line through the base point. -/
theorem congr (ha : HighSecond c x a D)
    (h : ∀ v : Amp, Amplitude v → (∀ m, Amplitude (weightAmp (labelWeight m) v)) →
      (fun r : ℝ => b (x + r • v)) =ᶠ[𝓝 (0 : ℝ)] (fun r : ℝ => a (x + r • v))) :
    HighSecond c x b D := by
  intro v hv hw
  obtain ⟨haDiff, g, hg, haSecond⟩ := ha v hv hw
  have he := h v hv hw
  refine ⟨?_, g, hg, haSecond.congr_of_eventuallyEq he.deriv⟩
  filter_upwards [haDiff, eventually_eventually_nhds.mpr he] with r hd hr
  exact hd.congr_of_eventuallyEq hr

/-- The two exterior factors give the same scalar but distinct orders
of the product with the middle first variation on the core. -/
theorem sandwich (ha : HighSecond c x a D) (hb : HighSecond c x b Q)
    {p q : Amp} {C K : ℝ}
    (hp : NewtonJetLine completedSectors x a p B C)
    (hq : NewtonJetLine completedSectors x b q W K) :
    HighSecond c x (fun y => (a y)^2 * b y) (newtonCubicSecond (a x) (b x) B D W Q) := by
  obtain ⟨XP, hXP⟩ := ordinaryStone_exists completedSectors hp.valid
  obtain ⟨XQ, hXQ⟩ := ordinaryStone_exists completedSectors hq.valid
  have hP : BroadLine c p B := ⟨hp.valid, hp.weighted, XP, hXP, hp.stone XP hXP⟩
  have hQ : BroadLine c q W := ⟨hq.valid, hq.weighted, XQ, hXQ, hq.stone XQ hXQ⟩
  intro v hv hw
  obtain ⟨haDiff, g, hg, haSecond⟩ := ha v hv hw
  obtain ⟨hbDiff, k, hk, hbSecond⟩ := hb v hv hw
  have hp' : HasDerivAt (fun r : ℝ => a (x + r • v)) (2 * (pairAmp v p).im) 0 := by
    rw [← pair_conj p v, Complex.conj_im]
    convert hp.deriv v hv hw using 1
    ring
  have hq' : HasDerivAt (fun r : ℝ => b (x + r • v)) (2 * (pairAmp v q).im) 0 := by
    rw [← pair_conj q v, Complex.conj_im]
    convert hq.deriv v hv hw using 1
    ring
  have hpq := hP.product hQ hv
  have hqp := hQ.product hP hv
  have hpp := hP.product hP hv
  have hMix := hpq.add hv hqp
  have hSquare := hpp.add hv (hg.smul (2 * a x))
  have hLeft := hk.smul ((a x)^2)
  have hMid := hMix.smul (a x)
  have hRight := hSquare.smul (b x)
  refine ⟨(haDiff.and hbDiff).mono (fun _ h => (h.1.pow 2).mul h.2), _,
    (hLeft.add hv hMid).add hv hRight, ?_⟩
  rw [hessian_pair_add hv (hLeft.add hv hMid) hRight, hessian_pair_add hv hLeft hMid,
    hessian_pair_smul, hessian_pair_smul, hessian_pair_smul,
    hessian_pair_add hv hpq hqp, hessian_pair_add hv hpp (hg.smul (2 * a x)),
    hessian_pair_smul, hessian_pair_product hv hp.valid hq.valid,
    hessian_pair_product hv hq.valid hp.valid, hessian_pair_product hv hp.valid hp.valid]
  simpa only [zero_smul, add_zero] using
    scalar_sandwich_second haDiff hbDiff hp' hq' haSecond hbSecond

end HighSecond

end QG.Scalar.Fields
