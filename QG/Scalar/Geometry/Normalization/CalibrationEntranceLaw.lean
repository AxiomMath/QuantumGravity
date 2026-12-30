import QG.Scalar.Geometry.Normalization.CalibrationWeylLaws
import QG.Boson.LegActions

/-! Exact entrance translation by the two physical loads in their certified order. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Recognition Witness Canonical.BH.Calibration

variable {c : Constants} {x : Realized c} {P : ScalarModel.BH.Shape} {δ J : ℝ}
  {g : ScalarModel.BH.Geometry P δ} {w : Field x} {A : Canonical.BH.Continuation g J}
  {a : ℝ} {p : Prior} {n : ℕ}

private theorem signal_smul_left (t : ℝ) (f b : Amp) :
    signal (t • f) b = t * signal f b := by
  change 2 * (pairAmp ((t : ℂ) • f) b).im = t * (2 * (pairAmp f b).im)
  rw [pair_smul_left, Complex.conj_ofReal]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem signal_dilate {L : ℝ} (hL : 0 < L) (f b : Amp) :
    signal (dilate L f) (dilate L b) = signal f b := by
  rw [signal, signal, dilate_pair hL]

private theorem calibrationTransport_trans (U V : Unitary x.H x.H) (ρ : State x.H) :
    calibrationTransport V (calibrationTransport U ρ) =
      calibrationTransport (U.trans V) ρ := rfl

/-- The state after undoing the macroscopic Weyl load and the small
physical shift. The ordinary recentering displacement remains installed. -/
def entranceUnloaded (T : Control p w A a n) (R : ℝ) : State x.H :=
  let L := length c R
  let load := w.W (R • dilate L (toAmp units (A.y a)))
  let shift := w.W (dilate L (R⁻¹ • (multiplier T.diff T.mass • T.velocity)))
  calibrationTransport (load.trans shift).symm (T.ρ R)

/-- For the actual physical generator the two loads translate the full
entrance law by the background and the prescribed first-order shift. -/
theorem calibration_entranceLaw (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = E.boundary S B) (T : Control p w A a n)
    {R : ℝ} (hR : 0 < R) (hy : Amplitude (toAmp units (A.y a)))
    (hv : Amplitude T.velocity) {f : Amp} (hf : Amplitude f) :
    linear w a R a f (T.ρ R) =
      (stateLaw (entranceUnloaded T R) (w.Φ (dilate (length c R) f))).map
        (fun y => y + (R * ell units f (A.y a) + R⁻¹ * (multiplier T.diff T.mass * signal T.velocity f))) := by
  let L := length c R
  let u := R • dilate L (toAmp units (A.y a))
  let v := dilate L (R⁻¹ • (multiplier T.diff T.mass • T.velocity))
  let b := dilate L f
  let σ := entranceUnloaded T R
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hu : Amplitude u := amplitude_smul (R : ℂ) (dilate_valid hL hy)
  have hv' : Amplitude v :=
    dilate_valid hL (amplitude_smul ((R⁻¹ : ℝ) : ℂ) (amplitude_smul (multiplier T.diff T.mass : ℂ) hv))
  have hb : Amplitude b := dilate_valid hL hf
  have hw (z : x.H.E) : x.wait 0 z = z := by
    rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  have hload : calibrationTransport (w.W v) (calibrationTransport (w.W u) σ) = T.ρ R := by
    rw [calibrationTransport_trans]
    let U := (w.W u).trans (w.W v)
    change calibrationTransport U (calibrationTransport U.symm (T.ρ R)) = T.ρ R
    generalize T.ρ R = ρ
    cases ρ
    simp [calibrationTransport]
  have h₁ := physical_calibrationWeylLaw w E S B hx hb hu σ
  have h₂ := physical_calibrationWeylLaw w E S B hx hb hv'
    (calibrationTransport (w.W u) σ)
  have hs₁ : signal u b = R * ell units f (A.y a) := by
    dsimp only [u, b]
    rw [signal_smul_left, signal_dilate hL, signal_energy]
  have hs₂ : signal v b = R⁻¹ * (multiplier T.diff T.mass * signal T.velocity f) := by
    dsimp only [v, b]
    rw [signal_dilate hL, signal_smul_left, signal_smul_left]
  unfold linear
  simp only [sub_self, mul_zero, hw]
  change stateLaw (T.ρ R) (w.Φ b) = _
  have hm₁ : Measurable (fun e : ℝ => e + signal u b) := measurable_id.add_const _
  have hm₂ : Measurable (fun e : ℝ => e + signal v b) := measurable_id.add_const _
  rw [← hload, h₂, h₁, Measure.map_map hm₂ hm₁,
    hs₁, hs₂]
  simp only [Function.comp_def, add_assoc]
  rfl

/-- On the entrance law the remaining first-moment calculation is for the
same unloaded state. The classical and first-order shifts are exact. -/
theorem calibration_entranceMean (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = E.boundary S B) (T : Control p w A a n)
    {R : ℝ} (hR : 0 < R) (hy : Amplitude (toAmp units (A.y a))) (hv : Amplitude T.velocity)
    {f : Amp} (hf : Amplitude f)
    (hInt : Integrable id (stateLaw (entranceUnloaded T R) (w.Φ (dilate (length c R) f)))) :
    meanChange T R a f =
      multiplier T.diff T.mass * signal T.velocity f +
        R * firstMoment (stateLaw (entranceUnloaded T R) (w.Φ (dilate (length c R) f))) id := by
  rw [meanChange, calibration_entranceLaw E S B hx T hR hy hv hf]
  unfold firstMoment
  have hm : Measurable (fun y : ℝ => y +
      (R * ell units f (A.y a) + R⁻¹ * (multiplier T.diff T.mass * signal T.velocity f))) :=
    measurable_id.add_const _
  rw [integral_map hm.aemeasurable measurable_id.aestronglyMeasurable]
  simp only [id_eq]
  rw [integral_add (show Integrable (fun y : ℝ => y) _ from hInt) (integrable_const _), integral_const]
  have hInv : R * R⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
  simp only [probReal_univ, one_smul]
  linear_combination (multiplier T.diff T.mass * signal T.velocity f) * hInv

end QG.Scalar.Geometry
