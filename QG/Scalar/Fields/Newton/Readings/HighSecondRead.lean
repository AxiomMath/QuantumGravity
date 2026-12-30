import QG.Scalar.Fields.Newton.Readings.HighSecond
import QG.Scalar.Fields.Newton.Readings.HighReadCurvature
import QG.Scalar.Fields.Newton.Readings.NewtonReadDirection

/-! The second derivative of composed physical readings and its joint-core Hessian. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private pair_move_weight from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget
open private pairAmp_im_real_smul_right from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadHessian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

set_option quotPrecheck false in
local notation "EndJ(" c ")" =>
  Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1))

private theorem read_pair_I (v z : Amp) :
    (pairAmp v (Complex.I • z)).im = (pairAmp v z).re := by
  rw [pair_smul_right]
  simp [Complex.mul_im]

private theorem read_pair_sum {ι : Type*} (J : Finset ι) {v : Amp} (hv : Amplitude v)
    {p : ι → Amp} (hp : ∀ j, Amplitude (p j)) :
    Amplitude (∑ j ∈ J, p j) ∧
      (pairAmp v (∑ j ∈ J, p j)).im = ∑ j ∈ J, (pairAmp v (p j)).im := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [pairAmp, zero_amplitude]
  | insert j J hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, pair_add_right (hp j) ih.1 hv,
      Complex.add_im, ih.2]
    exact ⟨amplitude_add (hp j) ih.1, rfl⟩

private theorem read_linear_pair {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    {v : Amp} (hv : Amplitude v) (p : Fin d → Amp) (hp : ∀ j, Amplitude (p j)) :
    Amplitude (newtonReadDirection g x p) ∧
      (pairAmp v (newtonReadDirection g x p)).im = fderiv ℝ g x (fun j => (pairAmp v (p j)).im) := by
  let q (j : Fin d) := (pairAmp v (p j)).im
  have hBasis : (∑ j, q j • (Pi.single j 1 : Fin d → ℝ)) = q := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  change Amplitude (newtonReadDirection g x p) ∧ _ = fderiv ℝ g x q
  unfold newtonReadDirection
  obtain ⟨ha, he⟩ := read_pair_sum Finset.univ hv
    (fun j => line_valid (hp j) (fderiv ℝ g x (Pi.single j 1)))
  refine ⟨ha, he.trans ?_⟩
  conv_rhs => rw [← hBasis]
  simp only [map_sum, map_smul, smul_eq_mul, pairAmp_im_real_smul_right]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem read_quadratic_pair {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (v : ValidAmp) (u : Fin d → Amp) (hu : ∀ j, Amplitude (u j)) :
    Amplitude (highReadVariation g x u v) ∧
      2 * (pairAmp v.val (highReadVariation g x u v)).im =
        iteratedFDeriv ℝ 2 g x (fun _ j => 2 * (pairAmp v.val (u j)).im) := by
  let p (j : Fin d) := 2 * (pairAmp v.val (u j)).im
  have hProduct (a : Fin 2 → Fin d) : Amplitude (broadProductDirection (u (a 0)) (u (a 1)) v) :=
    amplitude_add (line_valid (hu (a 1)) _) (line_valid (hu (a 0)) _)
  unfold highReadVariation
  obtain ⟨ha, he⟩ := read_pair_sum Finset.univ v.2 (fun a =>
    line_valid (hProduct a) (newtonReadCoefficient g x 2 a))
  refine ⟨ha, ?_⟩
  have hPair (a : Fin 2 → Fin d) :
      (pairAmp v.val (newtonReadCoefficient g x 2 a •
        broadProductDirection (u (a 0)) (u (a 1)) v)).im =
        newtonReadCoefficient g x 2 a * (p (a 0) * p (a 1)) := by
    rw [pairAmp_im_real_smul_right, broadProductDirection,
      pair_add_right (line_valid (hu (a 1)) _) (line_valid (hu (a 0)) _) v.2,
      Complex.add_im, pairAmp_im_real_smul_right, pairAmp_im_real_smul_right]
    dsimp only [p]
    ring
  simp_rw [he, hPair]
  have h := newton_read_components g x 2 p
  simp only [Nat.factorial_two, Nat.cast_ofNat, Fin.prod_univ_two] at h
  change 2 * (∑ a : Fin 2 → Fin d, newtonReadCoefficient g x 2 a * (p (a 0) * p (a 1))) =
    iteratedFDeriv ℝ 2 g x (fun _ => p)
  linarith only [h]

private theorem read_coordinate_deriv {f v : Amp} (hf : Amplitude f) (hv : Amplitude v)
    (L r : ℝ) (w : Space3 → ℝ)
    (hfW : Amplitude (weightAmp (newtonPulledWeight L r w) f))
    (hvW : Amplitude (weightAmp (newtonPulledWeight L r w) v)) (t : ℝ) :
    HasDerivAt (fun q : ℝ => newtonReading (f + q • v) L r w)
      (2 * (pairAmp v (Complex.I • weightAmp (newtonPulledWeight L r w) f)).im +
        (2 * (pairAmp v (Complex.I • weightAmp (newtonPulledWeight L r w) v)).im) * t) t := by
  let W := newtonPulledWeight L r w
  let a := newtonReading f L r w
  let b := (pairAmp v (Complex.I • weightAmp W f)).im
  let e := (pairAmp v (Complex.I • weightAmp W v)).im
  have hPoly (q : ℝ) : newtonReading (f + q • v) L r w = a + (2 * b) * q + e * q^2 := by
    change (pairAmp (f + q • v) (weightAmp W (f + q • v))).re = _
    rw [weighted_amp_add, weightAmp_real_smul]
    rw [pair_add_left hf (line_valid hv q) (amplitude_add hfW (line_valid hvW q)),
      pair_add_right hfW (line_valid hvW q) hf, pair_add_right hfW (line_valid hvW q) (line_valid hv q)]
    simp only [← Complex.coe_smul, pair_smul_left, pair_smul_right, Complex.conj_ofReal,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, a, newtonReading, b, e, read_pair_I]
    rw [← pair_move_weight W f v, ← pair_conj v (weightAmp W f), Complex.conj_re]
    ring
  have hd := (((hasDerivAt_id' t).const_mul (2 * b)).const_add a).fun_add
    (((hasDerivAt_id' t).pow 2).const_mul e)
  convert hd.congr_of_eventuallyEq (Eventually.of_forall hPoly) using 1
  simp only [b, e, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

/-- The scalar second derivative on a weighted line is represented by the
sum of the additive reading layer and the ordered quadratic reading layer. -/
theorem HighReadCurve.second {c : Constants} {d : ℕ} {L r κ K : ℝ}
    {w : Fin d → Space3 → ℝ} {hw' : ∀ j, Measurable (newtonPulledWeight L r (w j))}
    {I : Set ℝ} {f : ℝ → Amp} {A : Fin d → EndJ(c)} {U : Fin d → ℝ → EndJ(c)}
    (h : HighReadCurve c L r w hw' I f K A U) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : BroadSmoothCurve I f)
    (hκ : 0 ≤ κ) (hW : ∀ j k, |newtonPulledWeight L r (w j) k| ≤ κ * (c.hbar * ‖k‖)) :
    let x (s : ℝ) (j : Fin d) := newtonReading (f s) L r (w j)
    ∀ s ∈ I, HighSecond c (f s) (fun a => g (fun j => newtonReading a L r (w j)))
      (newtonReadLayer g (x s) A 1 + newtonReadLayer g (x s) (fun j => U j s) 2) := by
  intro x s hs v hv hvW
  let W (j : Fin d) := newtonPulledWeight L r (w j)
  let k (j : Fin d) (z : ValidAmp) := Complex.I • weightAmp (W j) z.val
  let u (j : Fin d) := k j ⟨f s, hf.valid s hs⟩
  let V : ValidAmp := ⟨v, hv⟩
  let p (j : Fin d) := 2 * (pairAmp v (u j)).im
  let q (j : Fin d) := (pairAmp v (k j V)).im
  let path (t : ℝ) (j : Fin d) := newtonReading (f s + t • v) L r (w j)
  let velocity (t : ℝ) (j : Fin d) := p j + (2 * q j) * t
  have hWeight {z : Amp} (hz : Amplitude z) (hzW : Amplitude (weightAmp (labelWeight 1) z))
      (j : Fin d) : Amplitude (weightAmp (W j) z) :=
    (moving_amplitude_energy_domination (hw' j) hκ (hW j)
      hz (selectedReceiver_freeLabel (c := c) hz hzW)).1
  have hPath (t : ℝ) : HasDerivAt path (velocity t) t :=
    hasDerivAt_pi.mpr fun j => read_coordinate_deriv (hf.valid s hs) hv L r (w j)
      (hWeight (hf.valid s hs) (hf.weighted s hs 1) j) (hWeight hv (hvW 1) j) t
  have hx : path 0 = x s := by funext j; simp [path, x]
  have hVelocity : velocity 0 = p := by funext j; simp [velocity]
  have hAcceleration : HasDerivAt velocity ((2 : ℝ) • q) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [velocity, Pi.smul_apply, smul_eq_mul, mul_one] using
      (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * q j)).const_add (p j))
  have hComp (t : ℝ) : HasDerivAt (g ∘ path) (fderiv ℝ g (path t) (velocity t)) t :=
    ((hg.differentiable (by simp) (path t)).hasFDerivAt).comp_hasDerivAt t (hPath t)
  have hDiff : ContDiff ℝ 1 (fderiv ℝ g) :=
    (contDiff_infty.mp hg 2).fderiv_right (by norm_num)
  have hd := (((hDiff.differentiable (by norm_num) (path 0)).hasFDerivAt).comp_hasDerivAt
    0 (hPath 0)).clm_apply hAcceleration
  have hSecond : HasDerivAt (deriv (g ∘ path))
      (iteratedFDeriv ℝ 2 g (x s) (fun _ => p) + fderiv ℝ g (x s) ((2 : ℝ) • q)) 0 := by
    have hValue : HasDerivAt (fun t => fderiv ℝ g (path t) (velocity t))
        (iteratedFDeriv ℝ 2 g (x s) (fun _ => p) + fderiv ℝ g (x s) ((2 : ℝ) • q)) 0 := by
      simpa only [Function.comp_apply, hx, hVelocity, iteratedFDeriv_two_apply] using hd
    exact hValue.congr_of_eventuallyEq (Eventually.of_forall fun t => (hComp t).deriv)
  have hAdd (j : Fin d) : BroadHessianAt c (fun z => (0 : ℝ) •
      (Complex.I • weightAmp (fun b => c.hbar * ‖b‖) z.val) + k j z) (A j) := by
    intro z hzW
    simpa only [zero_smul, zero_add] using
      high_additive_hessian c (hw' j) hκ (hW j) (h.graph j) z.2 hzW
  have hFirst : BroadHessianAt c (fun z => newtonReadDirection g (x s) (fun j => k j z))
      (newtonReadLayer g (x s) A 1) := by
    simpa only [Pi.zero_apply, map_zero, zero_smul, zero_add] using
      high_read_first_variation c g (x s) 0 k A (fun j => by simpa only [Pi.zero_apply] using hAdd j)
  have hLine (j : Fin d) : BroadLine c (u j) (U j s) := h.line j s hs
  have hQuadratic := high_read_variation c g (x s) u (fun j => U j s) hLine
  let P := newtonReadDirection g (x s) (fun j => k j V)
  let R := highReadVariation g (x s) u V
  refine ⟨Eventually.of_forall (fun t => (hComp t).differentiableAt), P + R,
    (hFirst.add hQuadratic) V hvW, ?_⟩
  obtain ⟨hP, hPairP⟩ := read_linear_pair g (x s) hv (fun j => k j V)
    (fun j => amplitude_smul _ (hWeight hv (hvW 1) j))
  obtain ⟨hR, hPairR⟩ := read_quadratic_pair g (x s) V u (fun j => (hLine j).amplitude)
  change HasDerivAt (deriv (g ∘ path)) (2 * (pairAmp v (P + R)).im) 0
  rw [pair_add_right hP hR hv, Complex.add_im, mul_add, hPairP, hPairR, add_comm]
  simpa only [map_smul, smul_eq_mul] using hSecond

end QG.Scalar.Fields
