import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVertexRegular

/-! First and second spacetime directional jets of the canonical TT metric. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private positionDensity positionDensity_cutoff positionDensity_formula flightPhase
  flightPhase_continuous freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private fourierFactor integrable_of_support_ball from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private compactIntegral_contDiff_one from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVertexRegular

private def flightIntegral (f : Space3 → ℂ) (p : Four) : ℂ :=
  ∫ k, cis (flightPhase k p) * f k

private def flightDerivativeDensity (V : Four) (f : Space3 → ℂ) (k : Space3) : ℂ :=
  (Complex.I * (flightPhase k V : ℂ)) * f k

private theorem flightDerivativeDensity_continuous (V : Four) {f : Space3 → ℂ}
    (hf : Continuous f) : Continuous (flightDerivativeDensity V f) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp
    (flightPhase_continuous.clm_apply continuous_const))).mul hf

private theorem flightIntegral_contDiff_one {f : Space3 → ℂ} (hf : Continuous f)
    {b : ℝ} (hSupp : ∀ k, b < ‖k‖ → f k = 0) : ContDiff ℝ 1 (flightIntegral f) := by
  let K := Metric.closedBall (0 : Space3) b
  let L (k : Space3) : Four →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (flightPhase k))
  let F (p : Four) (k : Space3) := cis (flightPhase k p) * f k
  let F' (p : Four) (k : Space3) : Four →L[ℝ] ℂ := f k • (cis (flightPhase k p) • L k)
  have hL : Continuous L := by
    unfold L
    exact (show Continuous (fun _ : Space3 => Complex.I) from continuous_const).smul
      (((ContinuousLinearMap.compL ℝ Four ℝ ℂ) Complex.ofRealCLM).continuous.comp flightPhase_continuous)
  have hPhase : Continuous (fun p : Four × Space3 => cis (flightPhase p.2 p.1)) := by
    unfold cis
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((flightPhase_continuous.comp continuous_snd).clm_apply continuous_fst))).cexp
  have hF : Continuous F.uncurry := hPhase.mul (hf.comp continuous_snd)
  have hF' : Continuous F'.uncurry := (hf.comp continuous_snd).smul
    (hPhase.smul (hL.comp continuous_snd))
  have hDeriv (p : Four) (k : Space3) : HasFDerivAt (fun q => F q k) (F' p k) p :=
    ((L k).hasFDerivAt.cexp).mul_const (f k)
  have hi := compactIntegral_contDiff_one (μ := volume) (K := K)
    (isCompact_closedBall _ _) Metric.isClosed_closedBall.measurableSet hF hF' hDeriv
  have he (p : Four) : (∫ k in K, F p k) = flightIntegral f p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro k hk
    simp [F, hSupp k (by simpa [K] using hk)]
  rwa [funext he] at hi

private theorem flightIntegral_fderiv {f : Space3 → ℂ} (hf : Continuous f)
    {b : ℝ} (hSupp : ∀ k, b < ‖k‖ → f k = 0) (p V : Four) :
    fderiv ℝ (flightIntegral f) p V = flightIntegral (flightDerivativeDensity V f) p := by
  let F (s : ℝ) (k : Space3) := cis (flightPhase k (p+s • V)) * f k
  let D (s : ℝ) (k : Space3) := cis (flightPhase k (p+s • V)) * flightDerivativeDensity V f k
  have hPhase (s : ℝ) : Continuous (fun k : Space3 => cis (flightPhase k (p+s • V))) := by
    unfold cis
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (flightPhase_continuous.clm_apply continuous_const))).cexp
  have hF (s : ℝ) : Continuous (F s) := (hPhase s).mul hf
  have hD (s : ℝ) : Continuous (D s) := (hPhase s).mul (flightDerivativeDensity_continuous V hf)
  have hBound : Integrable (fun k => ‖flightDerivativeDensity V f k‖) := by
    apply (flightDerivativeDensity_continuous V hf).norm.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
    intro k hk
    simp [flightDerivativeDensity, hSupp k (by simpa using hk)]
  have hDeriv (s : ℝ) (k : Space3) : HasDerivAt (fun t => F t k) (D s k) s := by
    have hLine := (hasDerivAt_const s p).add ((hasDerivAt_id' s).smul_const V)
    have hL := ((flightPhase k).hasFDerivAt.comp_hasDerivAt s hLine)
    have hC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hL
    have hExp := ((hC.const_mul Complex.I).cexp).mul_const (f k)
    simpa [F, D, cis, flightDerivativeDensity, mul_assoc] using hExp
  have hIntegral := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (bound := fun k => ‖flightDerivativeDensity V f k‖)
    (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    (integrable_of_support_ball (b := b) (hF 0) (fun k hk => by simp [F, hSupp k hk]))
    ((hD 0).aestronglyMeasurable)
    (ae_of_all _ fun k s _ => by
      change ‖cis (flightPhase k (p+s • V)) * flightDerivativeDensity V f k‖ ≤ _
      rw [norm_mul, show ‖cis (flightPhase k (p+s • V))‖ = 1 from
        Complex.norm_exp_I_mul_ofReal _, one_mul])
    hBound (ae_of_all _ fun k s _ => hDeriv s k)).2
  have hLine := (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id' 0).smul_const V)
  let γ : ℝ → Four := (fun _ => p) + fun s => s • V
  have hDiff : HasFDerivAt (flightIntegral f) (fderiv ℝ (flightIntegral f) p)
      (γ 0) := by
    simpa only [γ, Pi.add_apply, zero_smul, add_zero] using
      ((flightIntegral_contDiff_one hf hSupp).differentiable one_ne_zero p).hasFDerivAt
  have hComp := hDiff.comp_hasDerivAt (0 : ℝ) hLine
  simpa [D, flightIntegral] using hComp.unique hIntegral

private theorem flightIntegral_contDiff (m : ℕ) {f : Space3 → ℂ} (hf : Continuous f)
    {b : ℝ} (hSupp : ∀ k, b < ‖k‖ → f k = 0) : ContDiff ℝ m (flightIntegral f) := by
  induction m generalizing f with
  | zero => exact contDiff_zero.mpr (flightIntegral_contDiff_one hf hSupp).continuous
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨(flightIntegral_contDiff_one hf hSupp).differentiable one_ne_zero, by simp, fun V => ?_⟩
    simp_rw [flightIntegral_fderiv hf hSupp]
    exact ih (flightDerivativeDensity_continuous V hf) fun k hk =>
      by simp [flightDerivativeDensity, hSupp k hk]

theorem freeMetricEntry_contDiff (c : Constants) {z : Amp} (hz : Annular z) (i j : Axis) (m : ℕ) :
    ContDiff ℝ m (fun p => freeMetricEntry c z p i j) := by
  obtain ⟨hf,b,_,hSupp⟩ := positionDensity_cutoff c hz (tt i j)
  have he : (fun p => freeMetricEntry c z p i j) =
      fun p => (c.kappa * fourierFactor) * Complex.reCLM (flightIntegral (positionDensity c z (tt i j)) p) := by
    funext p
    rw [freeMetricEntry, positionDensity_formula c hz]
    simp only [flightIntegral, Complex.reCLM_apply]
    ring
  rw [he]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp (flightIntegral_contDiff m hf hSupp))

private theorem freeMetricEntry_fderiv (c : Constants) {z : Amp} (hz : Annular z)
    (i j : Axis) (p V : Four) :
    fderiv ℝ (fun q => freeMetricEntry c z q i j) p V =
      c.kappa * fourierFactor *
        (flightIntegral (flightDerivativeDensity V (positionDensity c z (tt i j))) p).re := by
  obtain ⟨hf,b,_,hSupp⟩ := positionDensity_cutoff c hz (tt i j)
  have he : (fun q => freeMetricEntry c z q i j) =
      fun q => (c.kappa * fourierFactor) * Complex.reCLM (flightIntegral (positionDensity c z (tt i j)) q) := by
    funext q
    rw [freeMetricEntry, positionDensity_formula c hz]
    simp only [flightIntegral, Complex.reCLM_apply]
    ring
  rw [he]
  have h := ((flightIntegral_contDiff_one hf hSupp).differentiable one_ne_zero p).hasFDerivAt
  have hd := (Complex.reCLM.hasFDerivAt.comp p h).const_mul (c.kappa * fourierFactor)
  change HasFDerivAt (fun q => (c.kappa * fourierFactor) *
    Complex.reCLM (flightIntegral (positionDensity c z (tt i j)) q)) _ p at hd
  rw [hd.fderiv]
  change c.kappa * fourierFactor *
    (fderiv ℝ (flightIntegral (positionDensity c z (tt i j))) p V).re = _
  rw [flightIntegral_fderiv hf hSupp]

/-- Mixed free TT metric jets are the same annular Fourier superposition
with one affine symbol for each spacetime directional derivative. -/
theorem freeMetricEntry_second_fderiv (c : Constants) {z : Amp} (hz : Annular z)
    (i j : Axis) (p V W : Four) :
    fderiv ℝ (fun q => fderiv ℝ (fun x => freeMetricEntry c z x i j) q V) p W =
      c.kappa * fourierFactor *
        (flightIntegral (flightDerivativeDensity W
          (flightDerivativeDensity V (positionDensity c z (tt i j)))) p).re := by
  obtain ⟨hf,b,_,hSupp⟩ := positionDensity_cutoff c hz (tt i j)
  let f := flightDerivativeDensity V (positionDensity c z (tt i j))
  have hf' : Continuous f := flightDerivativeDensity_continuous V hf
  have hSupp' (k : Space3) (hk : b < ‖k‖) : f k = 0 := by
    simp [f, flightDerivativeDensity, hSupp k hk]
  simp_rw [freeMetricEntry_fderiv c hz i j]
  change fderiv ℝ (fun q => (c.kappa * fourierFactor) * Complex.reCLM (flightIntegral f q)) p W = _
  have h := ((flightIntegral_contDiff_one hf' hSupp').differentiable one_ne_zero p).hasFDerivAt
  have hd := (Complex.reCLM.hasFDerivAt.comp p h).const_mul (c.kappa * fourierFactor)
  change HasFDerivAt (fun q => (c.kappa * fourierFactor) * Complex.reCLM (flightIntegral f q)) _ p at hd
  rw [hd.fderiv]
  change c.kappa * fourierFactor * (fderiv ℝ (flightIntegral f) p W).re = _
  rw [flightIntegral_fderiv hf' hSupp']


end QG.Scalar.Laboratory
