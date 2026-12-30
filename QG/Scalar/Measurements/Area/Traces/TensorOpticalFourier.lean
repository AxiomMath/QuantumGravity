import QG.Scalar.Measurements.Area.Traces.TensorMaster
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleCurvatureFourier
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFlux
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Measurements.Area.Traces.ScalarTrace

/-! The physical Fourier tensor integrated over the matched optical sphere. -/

noncomputable section
open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff InnerProductSpace Matrix Topology Interval

namespace QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Laboratory

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

open private positionDensity positionDensity_cutoff flightPhase flightPhase_continuous
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private markedTensorDensity markedTensorDensity_transverse from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleCurvatureFourier
open private tensorHarmonic_continuousOn from QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
open private matchedTensorProfile_eq_primitive from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFlux
open private opticalSymbol opticalSymbol_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalSymbol
open private annular_screen_everywhere fourierFactor from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private momentumAngleMeasure integrable_momentumAngle from QG.Scalar.Measurements.Area.Traces.ScalarTrace
open private tensorHarmonic_screen_properties continuous_tensorHarmonic_on_sphere
  from QG.Scalar.Measurements.Area.Traces.TensorTrace
open private opticalModeWeight opticalModeWeight_continuous raisedExp raisedExpSlope from QG.Scalar.Measurements.Area.Traces.TensorPhase
open private tensorFrequency tensorFrequency_norm tensorMaster tensorMasterSpeed tensorMaster_hasDeriv
  tensorMaster_weighted_hasSecond tensorMasterSpeed_data from QG.Scalar.Measurements.Area.Traces.TensorMaster

private def tensorMomentumDensity (c : Constants) (I : Band) (z : Amp) (j : ModeIndex) (k : Space3) : ℂ :=
  let n := ‖k‖⁻¹ • k
  cis (flightPhase k (2*I.center,0)) *
    ∑ i : Axis, ∑ l : Axis, (tensorHarmonic modes j n i l : ℂ)*positionDensity c z (tt i l) k

private def tensorAnnularWeight (c : Constants) (I : Band) (z : Amp) (j : ModeIndex) (k : Space3) : ℂ :=
  ((fourierFactor*(4*Real.pi) : ℝ) : ℂ) * tensorMomentumDensity c I z j k

private theorem positionDensity_eq_scale (c : Constants) (z : Amp) (i : Component) (k : Space3) :
    positionDensity c z i k =
      ((Real.sqrt (c.hbar * ‖k‖)/(Real.sqrt 2 * ‖k‖) : ℝ) : ℂ) * z k i := by
  simp only [positionDensity, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, Complex.ofReal_div]
  ring

private theorem positionDensity_annular_zero (c : Constants) {z : Amp} (hz : Annular z) :
    ∃ a b, 0 < a ∧ a < b ∧ ∀ k, ‖k‖ ∉ Icc a b → ∀ i : Component, positionDensity c z i k = 0 := by
  obtain ⟨_,_,a,b,ha,hab,h⟩ := hz
  exact ⟨a,b,ha,hab,fun k hk i => by rw [positionDensity_eq_scale, h k hk]; simp⟩

private theorem tensorAnnularWeight_data (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) :
    Continuous (tensorAnnularWeight c I z j) ∧
      ∃ a b, 0 < a ∧ a < b ∧ ∀ k, ‖k‖ ∉ Icc a b → tensorAnnularWeight c I z j k = 0 := by
  obtain ⟨a,b,ha,hab,hSupp⟩ := positionDensity_annular_zero c hz
  have hW (k : Space3) (hk : ‖k‖ ∉ Icc a b) : tensorAnnularWeight c I z j k = 0 := by
    simp [tensorAnnularWeight, tensorMomentumDensity, hSupp k hk]
  refine ⟨continuous_iff_continuousAt.mpr (fun k => ?_),a,b,ha,hab,hW⟩
  by_cases hk : k = 0
  · subst k
    apply continuousAt_const.congr
    filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with k hk
    exact (hW k (fun h => (mem_ball_zero_iff.mp hk).not_ge h.1)).symm
  · let d (v : Space3) : Space3 := ‖v‖⁻¹ • v
    have hd : ContinuousAt d k :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hk)).smul continuousAt_id
    have hN : d k ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hk)) hk
    have hPhase : Continuous (fun k : Space3 => cis (flightPhase k (2*I.center,0))) :=
      (by unfold cis; fun_prop : Continuous cis).comp (flightPhase_continuous.clm_apply continuous_const)
    have hS (i l : Axis) : ContinuousAt (fun v => tensorHarmonic modes j (d v) i l) k :=
      ((tensorHarmonic_continuousOn modes j i l _ hN).continuousAt
        (isOpen_compl_singleton.mem_nhds hN)).comp' hd
    have hSum (s : Finset Axis) {f : Axis → Space3 → ℂ}
        (hf : ∀ i ∈ s, ContinuousAt (f i) k) : ContinuousAt (fun v => ∑ i ∈ s, f i v) k := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (continuousAt_const (x := k) (y := (0 : ℂ)))
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj =>
          hf j (Finset.mem_insert_of_mem hj)))
    exact continuousAt_const.mul (hPhase.continuousAt.mul
      (hSum Finset.univ fun i _ => hSum Finset.univ fun l _ =>
        (Complex.continuous_ofReal.continuousAt.comp' (hS i l)).mul
          (positionDensity_cutoff c hz (tt i l)).1.continuousAt))

private theorem markedTensorDensity_trace_symm (c : Constants) {z : Amp} (hz : Annular z)
    (x : Four) (k : Space3) :
    (markedTensorDensity c z x k)ᵀ = markedTensorDensity c z x k ∧
      (markedTensorDensity c z x k).trace = 0 := by
  obtain ⟨hS,hTr,_⟩ := annular_screen_everywhere hz k
  let q : ℂ := cis (flightPhase k x) *
    ((Real.sqrt (c.hbar * ‖k‖)/(Real.sqrt 2 * ‖k‖) : ℝ) : ℂ)
  have h (i l : Axis) : markedTensorDensity c z x k i l = (q * z k (tt i l)).re := by
    unfold markedTensorDensity q
    simp only [Matrix.of_apply, positionDensity_eq_scale, mul_assoc]
  constructor
  · ext a b
    simp only [transpose_apply, h, hS b a]
  · simp only [Matrix.trace, Matrix.diag_apply, h, ← Complex.re_sum, ← Finset.mul_sum, hTr, mul_zero,
      Complex.zero_re]

private theorem positionDensity_smul (c : Constants) (z : Amp) (q : ℂ) (i : Component) (k : Space3) :
    positionDensity c (q • z) i k = q * positionDensity c z i k := by
  simp only [positionDensity_eq_scale, Pi.smul_apply, smul_eq_mul]
  ring

private theorem tensorMarkedDensity_phase (c : Constants) (I : Band) (z : Amp)
    {k : Space3} (hk : k ≠ 0) (n : Angle) (r : ℝ) :
    let e := ‖k‖⁻¹ • k
    let x : Four := (2*I.center,0)
    let p : Four := (2*I.center-r,r • n.val)
    let g := Complex.exp (tensorFrequency k*(r : ℂ)*(zonalCoordinate e n.val : ℂ))
    markedTensorDensity c z p k =
      g.re • markedTensorDensity c z x k - g.im • markedTensorDensity c ((-Complex.I) • z) x k := by
  intro e x p g
  have hE : k = ‖k‖ • e := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), one_smul]
  have hp : flightPhase k p = flightPhase k x + (2*‖k‖)*r*zonalCoordinate e n.val := by
    change ⟪k,r • n.val⟫_ℝ - ‖k‖*(2*I.center-r) =
      ⟪k,(0 : Space3)⟫_ℝ - ‖k‖*(2*I.center) + (2*‖k‖)*r*zonalCoordinate e n.val
    rw [inner_zero_right, real_inner_smul_right]
    have he : ⟪k,n.val⟫_ℝ = ‖k‖*⟪e,n.val⟫_ℝ := by
      conv_lhs => rw [hE]
      rw [real_inner_smul_left]
    rw [he]
    unfold zonalCoordinate
    ring
  have hPhase : cis (flightPhase k p) = g*cis (flightPhase k x) := by
    rw [hp]
    unfold cis
    dsimp only [g, tensorFrequency]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm]
    congr 2
    ring
  ext i l
  simp only [markedTensorDensity, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    positionDensity_smul, hPhase]
  rw [mul_assoc g, Complex.mul_re g, show cis (flightPhase k x) *
    (-Complex.I * positionDensity c z (tt i l) k) =
      -Complex.I * (cis (flightPhase k x) * positionDensity c z (tt i l) k) by ring,
    neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

private def tensorOpticalKernel (c : Constants) (I : Band) (z : Amp) (j : ModeIndex)
    (r : ℝ) (q : Space3 × Angle) : ℝ :=
  let A := opticalSymbol q.2.val q.1
  (-(fourierFactor*r^2)) *
    dot3 (tensorHarmonic modes j q.2.val)
      (A * markedTensorDensity c z (2*I.center-r,r • q.2.val) q.1 * Aᵀ)

private theorem tensorOpticalKernel_integrable (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) (r : ℝ) : Integrable (tensorOpticalKernel c I z j r) momentumAngleMeasure := by
  obtain ⟨a,b,ha,hab,hSupp⟩ := positionDensity_annular_zero c hz
  let Q := Space3 × Angle
  let hN (i : Axis) : Continuous (fun q : Q => q.2.val i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_subtype_val.comp continuous_snd)
  let hK (i : Axis) : Continuous (fun q : Q => q.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
  have hA (i l : Axis) : Continuous (fun q : Q => opticalSymbol q.2.val q.1 i l) := by
    unfold opticalSymbol
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply, smul_eq_mul]
    apply Continuous.sub ?_ ((hK i).mul (hN l))
    exact ((flightPhase_continuous.comp continuous_fst).clm_apply
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))).mul continuous_const
  have hS (i l : Axis) : Continuous (fun q : Q => tensorHarmonic modes j q.2.val i l) :=
    (continuous_apply l).comp ((continuous_apply i).comp
      ((continuous_tensorHarmonic_on_sphere modes j).comp continuous_snd))
  have hP : Continuous (fun q : Q => (2*I.center-r,r • q.2.val)) :=
    continuous_const.prodMk ((show Continuous (fun _ : Q => r) from continuous_const).smul
      (continuous_subtype_val.comp continuous_snd))
  have hPhase : Continuous (fun q : Q => cis (flightPhase q.1 (2*I.center-r,r • q.2.val))) :=
    (by unfold cis; fun_prop : Continuous cis).comp
      ((flightPhase_continuous.comp continuous_fst).clm_apply hP)
  have hZ (i l : Axis) : Continuous (fun q : Q =>
      markedTensorDensity c z (2*I.center-r,r • q.2.val) q.1 i l) :=
    Complex.continuous_re.comp (hPhase.mul
      ((positionDensity_cutoff c hz (tt i l)).1.comp continuous_fst))
  refine integrable_momentumAngle (b := b) ?_ ?_
  · unfold tensorOpticalKernel
    dsimp only
    simp only [dot3, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
      (hS i l).mul (continuous_finsetSum _ fun a _ => (continuous_finsetSum _ fun b _ =>
        (hA i b).mul (hZ b a)).mul (hA l a)))
  · intro q hq
    have h0 (i l : Axis) :
        markedTensorDensity c z (2*I.center-r,r • q.2.val) q.1 i l = 0 := by
      simp [markedTensorDensity, hSupp q.1 (fun h => hq.not_ge h.2)]
    simp only [tensorOpticalKernel, dot3, Matrix.mul_apply, h0, mul_zero, Finset.sum_const_zero, zero_mul]

private theorem tensorOpticalKernel_integral_eq (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) (r : ℝ) :
    ((∫ n : Angle, r^2 * screenOpticalCurvature c z (2*I.center-r,r • n.val) (-1,n.val)
      n.val (tensorHarmonic modes j n.val) ∂solid) / c.kappa) =
      ∫ k : Space3, ∫ n : Angle, tensorOpticalKernel c I z j r (k,n) ∂solid := by
  have hEq (n : Angle) :
      r^2 * screenOpticalCurvature c z (2*I.center-r,r • n.val) (-1,n.val) n.val
        (tensorHarmonic modes j n.val) =
      c.kappa * (∫ k : Space3, tensorOpticalKernel c I z j r (k,n)) := by
    rw [screenOpticalCurvature_eq_fourier c hz _ _
      (tensorHarmonic_screen_properties modes j (mem_sphere_zero_iff_norm.mp n.property)).1]
    simp only [tensorOpticalKernel, integral_const_mul]
    ring
  simp_rw [hEq, integral_const_mul, mul_div_cancel_left₀ _ (QG.Geometry.kappa_pos c).ne']
  have h := tensorOpticalKernel_integrable c I hz j r
  exact (integral_prod_symm _ h).symm.trans (integral_prod _ h)

private theorem dot3_second_smul (q : ℝ) (A Z : Mat3) : dot3 A (q • Z) = q * dot3 A Z := by
  rw [← one_smul ℝ A, dot3_scale, one_mul, one_smul]

private theorem dot3_second_sub (A Z W : Mat3) : dot3 A (Z-W) = dot3 A Z - dot3 A W := by
  simp only [dot3, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem tensorOpticalKernel_phase (c : Constants) (I : Band) (z : Amp)
    (j : ModeIndex) (r : ℝ) {k : Space3} (hk : k ≠ 0) (e n : Angle)
    (he : e.val = ‖k‖⁻¹ • k) :
    let Zr := markedTensorDensity c z (2*I.center,0) k
    let Zi := markedTensorDensity c ((-Complex.I) • z) (2*I.center,0) k
    let qPhase := tensorFrequency k * (r : ℂ)
    tensorOpticalKernel c I z j r (k,n) =
      (fourierFactor : ℂ).re * ((qPhase^2/4) *
        (((opticalModeWeight j e n Zr : ℂ) + Complex.I*(opticalModeWeight j e n Zi : ℂ)) *
          Complex.exp (qPhase*(zonalCoordinate e.val n.val : ℂ)))).re := by
  intro Zr Zi qPhase
  have hqPhase : qPhase^2/4 = ((-(‖k‖^2*r^2) : ℝ) : ℂ) := by
    dsimp only [qPhase, tensorFrequency]
    push_cast
    rw [mul_pow, mul_pow, Complex.I_sq]
    ring
  have hRe (q : ℂ) (u v : ℝ) :
      (((u : ℂ)+Complex.I*(v : ℂ))*q).re = q.re*u-q.im*v := by
    simp [Complex.mul_re, Complex.add_re, Complex.add_im, mul_comm]
  rw [hqPhase, Complex.re_ofReal_mul, Complex.ofReal_re, hRe]
  simp only [tensorOpticalKernel, opticalSymbol_eq n.val hk, ← he, tensorMarkedDensity_phase c I z hk,
    Matrix.smul_mul, Matrix.mul_smul, transpose_smul, smul_smul, mul_sub, sub_mul,
    dot3_second_smul, dot3_second_sub]
  unfold opticalModeWeight
  ring

private theorem tensorOpticalKernel_zero_momentum (c : Constants) (I : Band) (z : Amp)
    (j : ModeIndex) (r : ℝ) (n : Angle) :
    tensorOpticalKernel c I z j r (0,n) = 0 := by
  have hA : opticalSymbol n.val 0 = 0 := by ext a b; simp [opticalSymbol, flightPhase, vecMulVec_apply]
  simp [tensorOpticalKernel, hA, dot3]

private theorem tensorDensity_re_im_eq (c : Constants) (I : Band) (z : Amp) (j : ModeIndex)
    (k : Space3) (e : Angle) (he : e.val = ‖k‖⁻¹ • k) :
    tensorMomentumDensity c I z j k =
      (dot3 (tensorHarmonic modes j e.val) (markedTensorDensity c z (2*I.center,0) k) : ℂ) +
      Complex.I *
        (dot3 (tensorHarmonic modes j e.val) (markedTensorDensity c ((-Complex.I) • z) (2*I.center,0) k) : ℂ) := by
  let q := cis (flightPhase k (2*I.center,0))
  have hEntry (i l : Axis) :
      markedTensorDensity c ((-Complex.I) • z) (2*I.center,0) k i l =
        (q*positionDensity c z (tt i l) k).im := by
    change (q*positionDensity c ((-Complex.I) • z) (tt i l) k).re = _
    rw [positionDensity_smul, ← mul_assoc, mul_comm q, mul_assoc, neg_mul,
      Complex.neg_re, Complex.I_mul_re, neg_neg]
  apply Complex.ext
  · simp only [tensorMomentumDensity, ← he, Finset.mul_sum, Complex.re_sum, Complex.add_re,
      Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero, dot3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [mul_left_comm, Complex.re_ofReal_mul]
      rfl
  · simp only [tensorMomentumDensity, ← he, Finset.mul_sum, Complex.im_sum, Complex.add_im,
      Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add, dot3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [mul_left_comm, Complex.im_ofReal_mul, hEntry]

private theorem tensorDensity_unit_transverse (c : Constants) {z : Amp} (hz : Annular z)
    (I : Band) {k : Space3} (e : Angle) (he : e.val = ‖k‖⁻¹ • k) :
    e.val.ofLp ᵥ* markedTensorDensity c z (2*I.center,0) k = 0 := by
  funext j
  have h := congrFun (markedTensorDensity_transverse c hz (2*I.center,0) k) j
  change (∑ i : Axis, k i * markedTensorDensity c z (2*I.center,0) k i j) = 0 at h
  change (∑ i : Axis, e.val i * markedTensorDensity c z (2*I.center,0) k i j) = 0
  simp only [he, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h, mul_zero]

private theorem tensorOpticalKernel_angular (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    (j : ModeIndex) (hj : j.type ≠ .scalar) (r : ℝ) (k : Space3) :
    (∫ n : Angle, tensorOpticalKernel c I z j r (k,n) ∂solid) =
      (tensorAnnularWeight c I z j k *
        (2*raisedExp j.degree (tensorFrequency k) r +
          (r : ℂ)*raisedExpSlope j.degree (tensorFrequency k) r)).re := by
  by_cases hk : k = 0
  · subst k
    simp [tensorOpticalKernel_zero_momentum, tensorAnnularWeight, tensorMomentumDensity,
      positionDensity_eq_scale]
  · have hp := norm_pos_iff.mpr hk
    let e : Angle := ⟨‖k‖⁻¹ • k, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])⟩
    let Zr := markedTensorDensity c z (2*I.center,0) k
    let Zi := markedTensorDensity c ((-Complex.I) • z) (2*I.center,0) k
    let a := tensorFrequency k
    let qPhase := a*(r : ℂ)
    let H (Z : Mat3) (n : Angle) := (opticalModeWeight j e n Z : ℂ) *
      Complex.exp (qPhase*(zonalCoordinate e.val n.val : ℂ))
    let D := 2*raisedExp j.degree a r+(r : ℂ)*raisedExpSlope j.degree a r
    have hPhase (n : Angle) : tensorOpticalKernel c I z j r (k,n) =
        fourierFactor * ((qPhase^2/4)*(H Zr n + Complex.I*H Zi n)).re := by
      rw [tensorOpticalKernel_phase c I z j r hk e n rfl]
      simp only [Complex.ofReal_re, H, qPhase, a]
      congr 2
      ring
    have hC (Z : Mat3) : Continuous (H Z) := by
      unfold H
      have hv : Continuous (fun n : Angle => zonalCoordinate e.val n.val) := by unfold zonalCoordinate; fun_prop
      exact (Complex.continuous_ofReal.comp (opticalModeWeight_continuous j e Z)).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp hv)).cexp)
    have hInt (Z : Mat3) : Integrable (H Z) solid :=
      (hC Z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hRe : ∫ n : Angle, ((qPhase^2/4)*(H Zr n+Complex.I*H Zi n)).re ∂solid =
        (∫ n : Angle, (qPhase^2/4)*(H Zr n+Complex.I*H Zi n) ∂solid).re := by
      have hJ : Integrable (fun n : Angle => (qPhase^2/4)*(H Zr n+Complex.I*H Zi n)) solid :=
        ((hInt Zr).add ((hInt Zi).const_mul Complex.I)).const_mul (qPhase^2/4)
      simpa only [RCLike.re_eq_complex_re] using (integral_re (𝕜 := ℂ) hJ)
    have hProj (q : Amp) (hq : Annular q) :
        qPhase^2/4*(∫ n, H (markedTensorDensity c q (2*I.center,0) k) n ∂solid) =
          ((4*Real.pi : ℝ) : ℂ) *
            (dot3 (tensorHarmonic modes j e.val) (markedTensorDensity c q (2*I.center,0) k) : ℂ) * D := by
      obtain ⟨hs,ht⟩ := markedTensorDensity_trace_symm c hq (2*I.center,0) k
      exact tensorPhase_projection j hj e hs ht (tensorDensity_unit_transverse c hq I e rfl) a r
    have hSplit : qPhase^2/4 * ((∫ n, H Zr n ∂solid) + Complex.I*(∫ n, H Zi n ∂solid)) =
        (((4*Real.pi : ℝ) : ℂ)*tensorMomentumDensity c I z j k) * D := by
      rw [mul_add, mul_left_comm (qPhase^2/4) Complex.I, show qPhase^2/4*(∫ n, H Zr n ∂solid) = _ from hProj z hz,
        show qPhase^2/4*(∫ n, H Zi n ∂solid) = _ from hProj _ (annular_const_smul _ hz),
        tensorDensity_re_im_eq c I z j k e rfl]
      ring
    simp only [hPhase, integral_const_mul, hRe]
    rw [integral_add (hInt Zr) ((hInt Zi).const_mul Complex.I), integral_const_mul, hSplit,
      ← Complex.re_ofReal_mul]
    unfold tensorAnnularWeight
    push_cast
    dsimp only [D, a]
    congr 1
    ring

/-- The physical tensor cone profile has the radial master at every
positive radius, with its constant fixed by the same vertex. -/
theorem tensorProfile_eq_master (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) (j : ModeIndex)
    (hj : j.type ≠ .scalar) :
    EqOn (Canonical.FlatCone.profile c modes z U j)
      (tensorMaster j.degree (tensorAnnularWeight c I z j)) (Ioi 0) := by
  let w := tensorAnnularWeight c I z j
  obtain ⟨hW,a,b,ha,hab,hSupp⟩ := tensorAnnularWeight_data c I hz j
  have hb : 0 ≤ b := (ha.trans hab).le
  have hSup (k : Space3) (hk : b < ‖k‖) : w k = 0 :=
    hSupp k (fun h => hk.not_ge h.2)
  have hw : Integrable w := hW.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
      (fun k hk => hSup k (by simpa only [mem_closedBall, dist_zero_right, not_le] using hk)))
  have hl : 0 < j.degree := (by decide : 0 < 2).trans_le (j.high hj)
  have hMaster₀ : Tendsto (tensorMaster j.degree w) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (tensorMaster j.degree w) (𝓝[>] (0 : ℝ))
        (𝓝 (tensorMaster j.degree w 0)) :=
      (tensorMaster_hasDeriv hl hw hb hSup 0).continuousAt.continuousWithinAt.tendsto
    simpa only [tensorMaster, intervalIntegral.integral_same] using h
  rw [matchedTensorProfile_eq_primitive c modes z U hj]
  refine tensorT_radiusStrain_eq_of_second_master
    (matchedSky_tensorRadiusStrain_continuousOn hz hU modes j) hMaster₀ ?_
  dsimp only
  intro r hr
  obtain ⟨hDiff,hWeighted⟩ := tensorHarmonic_weightedStrain_hasDerivAt hz hU modes j hr
  have hM := tensorMaster_hasDeriv hl hw hb hSup r
  have hM₂ := tensorMaster_weighted_hasSecond hl hw hb hSup r
  refine ⟨hDiff, ((hasDerivAt_id' r).fun_mul hM).differentiableAt,
    hWeighted.differentiableAt, hM₂.differentiableAt, ?_⟩
  rw [hWeighted.deriv, hM₂.deriv, tensorOpticalKernel_integral_eq c I hz j r]
  simp only [tensorOpticalKernel_angular c I hz j hj]
  obtain ⟨hS,hS',_⟩ := tensorMasterSpeed_data hl hw hb hSup r
  have hInt (k : Space3) :
      w k*(2*raisedExp j.degree (tensorFrequency k) r +
          (r : ℂ)*raisedExpSlope j.degree (tensorFrequency k) r) =
      2*(w k*raisedExp j.degree (tensorFrequency k) r) +
        (r : ℂ)*(w k*raisedExpSlope j.degree (tensorFrequency k) r) := by ring
  have hRearrange :
      (∫ k : Space3, (tensorAnnularWeight c I z j k *
        (2*raisedExp j.degree (tensorFrequency k) r +
          (r : ℂ)*raisedExpSlope j.degree (tensorFrequency k) r)).re) =
      ∫ k : Space3, (2*(w k*raisedExp j.degree (tensorFrequency k) r) +
        (r : ℂ)*(w k*raisedExpSlope j.degree (tensorFrequency k) r)).re := by
    apply integral_congr_ae
    exact ae_of_all _ fun k => congrArg Complex.re (hInt k)
  rw [hRearrange]
  have hRe := integral_re (𝕜 := ℂ)
    ((hS.const_mul (2 : ℂ)).add (hS'.const_mul (r : ℂ)))
  simp only [RCLike.re_eq_complex_re, Pi.add_apply] at hRe
  rw [hRe]
  have hSplit := integral_add (hS.const_mul (2 : ℂ)) (hS'.const_mul (r : ℂ))
  rw [hSplit, integral_const_mul, integral_const_mul]
  simp [tensorMasterSpeed, Complex.mul_re]

end QG.Scalar.Measurements.Area.Cone
