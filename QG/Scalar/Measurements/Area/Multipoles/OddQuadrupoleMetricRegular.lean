import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedSky
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVelocity

/-! Fourier regularity of the canonical free metric at small signed amplitudes. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ComplexConjugate ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open private inverseReal_double fourierFactor plane phaseTime freeFlight_scalar_spectrum
  integrable_of_support_ball annular_screen_everywhere
  from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private position_real_smul from QG.Scalar.Measurements.Area.Modular.AreaInverse

private def positionDensity (c : Constants) (z : Amp) (i : Component) (k : Space3) : ℂ :=
  toEnergy c z k i / (Real.sqrt 2 * ‖k‖ : ℝ)

private theorem positionDensity_cutoff (c : Constants) {z : Amp} (hz : Annular z) (i : Component) :
    Continuous (positionDensity c z i) ∧
      ∃ b > (0 : ℝ), ∀ k, b < ‖k‖ → positionDensity c z i k = 0 := by
  obtain ⟨_, hz, a, b, ha, hab, hzero⟩ := hz
  have h (k : Space3) (hk : ‖k‖ ∉ Icc a b) : positionDensity c z i k = 0 := by
    simp [positionDensity, toEnergy, weightedAmp, hzero k hk]
  refine ⟨continuous_iff_continuousAt.mpr fun k => ?_, b, ha.trans hab, fun k hk =>
    h k fun hm => hk.not_ge hm.2⟩
  by_cases hk : k = 0
  · subst k
    have he : positionDensity c z i =ᶠ[𝓝 (0 : Space3)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with k hk
      exact h k (fun hm => (mem_ball_zero_iff.mp hk).not_ge hm.1)
    exact continuousAt_const.congr he.symm
  · have hp : Continuous (fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖) : ℂ)) := by fun_prop
    have hq : Continuous (fun k : Space3 => (Real.sqrt 2 * ‖k‖ : ℝ)) := by fun_prop
    unfold positionDensity toEnergy weightedAmp
    simp only [Pi.smul_apply, Complex.real_smul]
    exact (hp.mul (hz i 0).continuous).continuousAt.div
      (Complex.continuous_ofReal.comp hq).continuousAt
      (Complex.ofReal_ne_zero.mpr (by positivity [norm_pos_iff.mpr hk]))

private def flightPhase (k : Space3) : Four →L[ℝ] ℝ :=
  (innerSL ℝ k).comp (ContinuousLinearMap.snd ℝ ℝ Space3) -
    ‖k‖ • ContinuousLinearMap.fst ℝ ℝ Space3

private theorem flightPhase_continuous : Continuous flightPhase := by
  unfold flightPhase
  exact ((ContinuousLinearMap.compL ℝ Four Space3 ℝ).flip
    (ContinuousLinearMap.snd ℝ ℝ Space3)).continuous.comp (innerSL ℝ).continuous |>.sub
    (continuous_norm.smul continuous_const)

private theorem positionDensity_formula (c : Constants) {z : Amp} (hz : Annular z)
    (i : Component) (p : Four) :
    position (freeFlight p.1 (toEnergy c z)) i p.2 =
      fourierFactor * (∫ k, cis (flightPhase k p) * positionDensity c z i k).re := by
  obtain ⟨hC,b,_,hSupp⟩ := positionDensity_cutoff c hz i
  let f (k : Space3) := phaseTime k p.1 * positionDensity c z i k
  have hP : Continuous (fun k : Space3 => phaseTime k p.1) := by unfold phaseTime cis; fun_prop
  have hI : Integrable f := integrable_of_support_ball (b := b) (hP.mul hC)
    (fun k hk => by simp [f,hSupp k hk])
  have he (k : Space3) :
      freeFlight p.1 (toEnergy c z) k i / (Real.sqrt 2 * ‖k‖ : ℝ) = f k := by
    unfold f freeFlight phaseTime cis positionDensity
    rw [← mul_div_assoc]
    congr 2
    push_cast
    ring
  have hm (k : Space3) : realMate (freeFlight p.1 (toEnergy c z)) k i /
      (Real.sqrt 2 * ‖k‖ : ℝ) = conj (f (-k)) := by
    simpa only [realMate, map_div₀, Complex.conj_ofReal, norm_neg] using congrArg conj (he (-k))
  unfold position
  simp_rw [add_div, he, hm]
  rw [inverseReal_double hI]
  unfold inverseReal fourierFactor
  have hInt : (∫ k, cis ⟪k,p.2⟫_ℝ * f k) =
      ∫ k, cis (flightPhase k p) * positionDensity c z i k := by
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      change cis ⟪k,p.2⟫_ℝ * (cis (-‖k‖ * p.1) * _) = _
      rw [← mul_assoc]
      congr 1
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      change Complex.I * (⟪k,p.2⟫_ℝ : ℂ) + Complex.I * (↑(-‖k‖ * p.1) : ℂ) =
        Complex.I * (↑(⟪k,p.2⟫_ℝ - ‖k‖ * p.1) : ℂ)
      push_cast
      ring
  rw [hInt, mul_assoc]

private theorem compactFreePosition_differentiable {f : Space3 → ℂ} (hf : Continuous f)
    {b : ℝ} (hSupp : ∀ k, b < ‖k‖ → f k = 0) :
    Differentiable ℝ (fun p : Four => ∫ k, cis (flightPhase k p) * f k) := by
  let L (k : Space3) : Four →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (flightPhase k))
  let F (p : Four) (k : Space3) := cis (flightPhase k p) * f k
  let F' (p : Four) (k : Space3) : Four →L[ℝ] ℂ :=
    f k • (cis (flightPhase k p) • L k)
  have hL : Continuous L := by
    unfold L
    exact (show Continuous (fun _ : Space3 => Complex.I) from continuous_const).smul
      (((ContinuousLinearMap.compL ℝ Four ℝ ℂ) Complex.ofRealCLM).continuous.comp flightPhase_continuous)
  have hP (p : Four) : Continuous (fun k => cis (flightPhase k p)) := by
    unfold cis
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (flightPhase_continuous.clm_apply continuous_const))).cexp
  have hF (p : Four) : Continuous (F p) := (hP p).mul hf
  have hB : Integrable (fun k : Space3 => ‖f k‖ * ‖L k‖) := by
    apply (hf.norm.mul hL.norm).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b) fun k hk => ?_
    change ‖f k‖ * ‖L k‖ = 0
    rw [hSupp k (by simpa using hk), norm_zero, zero_mul]
  have hBound (k : Space3) (q : Four) : ‖F' q k‖ ≤ ‖f k‖ * ‖L k‖ := by
    simp [F', norm_smul, cis, Complex.norm_exp_I_mul_ofReal]
  have hDiff (k : Space3) (q : Four) : HasFDerivAt (fun p => F p k) (F' q k) q :=
    ((L k).hasFDerivAt.cexp).mul_const (f k)
  intro p
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (bound := fun k => ‖f k‖ * ‖L k‖) (x₀ := p)
    (s := univ) univ_mem (Eventually.of_forall fun q => (hF q).aestronglyMeasurable)
    (integrable_of_support_ball (b := b) (hF p) (fun k hk => by simp [F,hSupp k hk]))
    ((hf.smul ((hP p).smul hL)).aestronglyMeasurable)
    (ae_of_all _ fun k q _ => hBound k q) hB
    (ae_of_all _ fun k q _ => hDiff k q)).differentiableAt

private theorem annularFreePosition_differentiable (c : Constants) {z : Amp} (hz : Annular z)
    (i : Component) :
    Differentiable ℝ (fun p : Four => position (freeFlight p.1 (toEnergy c z)) i p.2) := by
  obtain ⟨hC,b,_,hSupp⟩ := positionDensity_cutoff c hz i
  simp_rw [positionDensity_formula c hz]
  exact (Complex.reCLM.differentiable.comp (compactFreePosition_differentiable hC hSupp)).const_mul _

private def freeMetricEntry (c : Constants) (z : Amp) (p : Four) (i j : Axis) : ℝ :=
  c.kappa * position (freeFlight p.1 (toEnergy c z)) (tt i j) p.2

private def flatBlock (h : Mat3) : Tensor :=
  Matrix.of (Fin.cases (Fin.cases (-1) (fun _ => 0))
    (fun i => Fin.cases 0 (h i)))

private theorem flatBlock_det (h : Mat3) : (flatBlock h).det = -h.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [flatBlock, of_apply, Fin.cases_zero, Fin.sum_univ_succ, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero, Fin.cases_succ,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero, neg_one_mul]
  rfl

private theorem flatCone_metric_block (c : Constants) (z : Amp) (a : ℝ) (p : Four) :
    Canonical.FlatCone.metric c z a p =
      flatBlock (1 + a • Matrix.of (freeMetricEntry c z p)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  all_goals simp [Canonical.FlatCone.metric, metricPath, liftMetric, assemble, spatialMetric,
    Canonical.FlatCone.wave, position_real_smul, freeMetricEntry, flatBlock, Matrix.one_apply,
    kr, mul_left_comm]

private theorem freeMetricEntry_symm (c : Constants) {z : Amp} (hz : Annular z)
    (p : Four) (i j : Axis) : freeMetricEntry c z p i j = freeMetricEntry c z p j i := by
  unfold freeMetricEntry position
  congr 2
  funext k
  simp only [freeFlight, toEnergy, weightedAmp, Pi.smul_apply, realMate]
  rw [(annular_screen_everywhere hz k).1 i j, (annular_screen_everywhere hz (-k)).1 i j]

private theorem freeMetricEntry_bound (c : Constants) {z : Amp} (hz : Annular z)
    (p : Four) (i j : Axis) :
    |freeMetricEntry c z p i j| ≤
      |c.kappa * fourierFactor| * ∫ k, ‖positionDensity c z (tt i j) k‖ := by
  unfold freeMetricEntry
  rw [positionDensity_formula c hz, ← mul_assoc, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le ?_ ?_)
  · obtain ⟨hc,b,_,hb⟩ := positionDensity_cutoff c hz (tt i j)
    exact (integrable_of_support_ball (b := b) hc hb).norm
  · exact ae_of_all _ fun k => by simp [cis, Complex.norm_exp_I_mul_ofReal]

/-- The freely propagated annular TT metric has differentiable entries,
is symmetric, and is uniformly nondegenerate for small signed amplitudes. -/
theorem flatCone_metric_regular (c : Constants) {z : Amp} (hz : Annular z) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p : Four,
      (Canonical.FlatCone.metric c z a p)ᵀ = Canonical.FlatCone.metric c z a p ∧
        IsUnit (Canonical.FlatCone.metric c z a p).det ∧
        ∀ i j, DifferentiableAt ℝ (fun q => Canonical.FlatCone.metric c z a q i j) p := by
  let M : Mat3 := Matrix.of fun i j => |c.kappa * fourierFactor| *
    ∫ k, ‖positionDensity c z (tt i j) k‖
  let K : Set Mat3 := {h | ∀ i j, h i j ∈ Icc (-M i j) (M i j)}
  have hK : IsCompact K := by
    have he : K = pi univ (fun i => pi univ (fun j => Icc (-M i j) (M i j))) := by
      ext h
      constructor
      · exact fun hh i _ j _ => hh i j
      · exact fun hh i j => hh i (mem_univ _) j (mem_univ _)
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hUniform : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ h ∈ K, (1 + a • h : Mat3).det ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro h _
    have hc : Continuous (fun w : ℝ × Mat3 => (1 + w.1 • w.2 : Mat3).det) := by fun_prop
    have hAt : (1 + (0 : ℝ) • h : Mat3).det ≠ 0 := by simp
    exact (hc.continuousAt (x := (0,h))).eventually_ne hAt
  filter_upwards [hUniform] with a ha p
  constructor
  · rw [flatCone_metric_block]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    all_goals simp [flatBlock, transpose_apply, Matrix.one_apply, eq_comm,
      freeMetricEntry_symm c hz p]
  constructor
  · rw [flatCone_metric_block, flatBlock_det, isUnit_iff_ne_zero, neg_ne_zero]
    apply ha
    intro i j
    exact abs_le.mp (freeMetricEntry_bound c hz p i j)
  · intro i j
    simp_rw [flatCone_metric_block]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact (((annularFreePosition_differentiable c hz (tt i j) p).const_mul c.kappa).const_mul a).const_add _

/-- The canonical screen differential is orthogonal to the generator of an
actual signed matched ray for all sufficiently small amplitudes. -/
theorem matchedSky_tangentGauss {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {n v : Space3} (hn : ‖n‖ = 1) (hv : ⟪n,v⟫_ℝ = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in 𝓝 (0 : ℝ), metricPair (Canonical.FlatCone.metric c z a (U a n r))
      (deriv (U a n) r) (fderiv ℝ (fun m => U a m r) n v) = 0 :=
  matchedSky_tangentGauss_of_metric_regular hU (flatCone_metric_regular c hz) hn hv hr


end QG.Scalar.Laboratory
