import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFourierJets
import QG.Scalar.Measurements.Area.Multipoles.FlatWaveKirchhoff

/-! Spacetime differentiation of the free Fourier flight on the smooth energy core. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel hiding moment
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private flightPhase flightPhase_continuous from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular

private def phaseGenerator (k : Space3) : Four →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (flightPhase k)

private theorem phaseGenerator_continuous : Continuous phaseGenerator := by
  exact (continuous_const (y := Complex.I)).smul
    (((ContinuousLinearMap.compL ℝ Four ℝ ℂ) Complex.ofRealCLM).continuous.comp
      flightPhase_continuous)

private def flightRead (f : Space3 → ℂ) (p : Four) : ℂ :=
  ∫ k, cis (flightPhase k p) * f k

private theorem phase_continuous_frequency (p : Four) :
    Continuous (fun k => cis (flightPhase k p)) := by
  unfold cis
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (flightPhase_continuous.clm_apply continuous_const))).cexp

private theorem norm_cis (θ : ℝ) : ‖cis θ‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal θ

private theorem flightRead_hasFDerivAt {f : Space3 → ℂ} (hf : Integrable f)
    (hMoment : Integrable (fun k => ‖f k‖ * ‖phaseGenerator k‖)) (p : Four) :
    HasFDerivAt (flightRead f)
      (∫ k, f k • (cis (flightPhase k p) • phaseGenerator k)) p := by
  let F (q : Four) (k : Space3) := cis (flightPhase k q) * f k
  let F' (q : Four) (k : Space3) := f k • (cis (flightPhase k q) • phaseGenerator k)
  have hmeas (q : Four) : AEStronglyMeasurable (F q) volume :=
    (phase_continuous_frequency q).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hInt (q : Four) : Integrable (F q) :=
    hf.mono (hmeas q) (.of_forall fun k => by simp [F, norm_cis])
  have hBound (k : Space3) (q : Four) : ‖F' q k‖ ≤ ‖f k‖ * ‖phaseGenerator k‖ := by
    simp [F', norm_smul, norm_cis]
  have hd (k : Space3) (q : Four) : HasFDerivAt (fun z => F z k) (F' q k) q :=
    ((phaseGenerator k).hasFDerivAt.cexp).mul_const (f k)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (bound := fun k => ‖f k‖ * ‖phaseGenerator k‖) (x₀ := p)
    (s := univ) univ_mem (.of_forall hmeas) (hInt p)
    (hf.aestronglyMeasurable.smul ((phase_continuous_frequency p).aestronglyMeasurable.smul
      phaseGenerator_continuous.aestronglyMeasurable))
    (.of_forall fun k q _ => hBound k q) hMoment (.of_forall fun k q _ => hd k q)

private theorem flightRead_fderiv {f : Space3 → ℂ} (hf : Integrable f)
    (hMoment : Integrable (fun k => ‖f k‖ * ‖phaseGenerator k‖)) (p V : Four) :
    fderiv ℝ (flightRead f) p V = flightRead (fun k => phaseGenerator k V * f k) p := by
  rw [(flightRead_hasFDerivAt hf hMoment p).fderiv]
  let E := ContinuousLinearMap.apply ℝ ℂ V
  have hInt : Integrable (fun k => f k • (cis (flightPhase k p) • phaseGenerator k)) := by
    apply hMoment.mono
    · exact hf.aestronglyMeasurable.smul
        ((phase_continuous_frequency p).aestronglyMeasurable.smul
          phaseGenerator_continuous.aestronglyMeasurable)
    · exact .of_forall fun k => by simp [norm_smul, norm_cis]
  change E (∫ k, f k • (cis (flightPhase k p) • phaseGenerator k)) = _
  rw [← E.integral_comp_comm hInt]
  apply integral_congr_ae
  exact .of_forall fun k => by
    change f k * (cis (flightPhase k p) * phaseGenerator k V) =
      cis (flightPhase k p) * (phaseGenerator k V * f k)
    ring

private theorem flightRead_continuous {f : Space3 → ℂ} (hf : Integrable f) :
    Continuous (flightRead f) := by
  refine continuous_of_dominated (bound := fun k => ‖f k‖)
    (fun p => (phase_continuous_frequency p).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (fun p => .of_forall fun k => by simp [norm_cis]) hf.norm ?_
  exact .of_forall fun k => by
    unfold cis
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (flightPhase k).continuous)).cexp).mul continuous_const

private theorem flightRead_contDiff {f : Space3 → ℂ}
    (hf : Integrable f) (h : ∀ n : ℕ, Integrable (fun k => ‖f k‖ * ‖phaseGenerator k‖ ^ n))
    (n : ℕ) : ContDiff ℝ n (flightRead f) := by
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr (flightRead_continuous hf)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    have hOne : Integrable (fun k => ‖f k‖ * ‖phaseGenerator k‖) := by
      simpa only [pow_one] using h 1
    refine ⟨fun p => (flightRead_hasFDerivAt hf hOne p).differentiableAt, by simp, fun V => ?_⟩
    simp_rw [flightRead_fderiv hf hOne]
    let g (k : Space3) := phaseGenerator k V * f k
    have hg : AEStronglyMeasurable g volume :=
      (phaseGenerator_continuous.clm_apply continuous_const).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    have hG (m : ℕ) : Integrable (fun k => ‖g k‖ * ‖phaseGenerator k‖ ^ m) := by
      apply ((h (m+1)).const_mul ‖V‖).mono
        (hg.norm.mul (phaseGenerator_continuous.norm.pow m).aestronglyMeasurable)
      refine .of_forall fun k => ?_
      change |‖g k‖ * ‖phaseGenerator k‖ ^ m| ≤ |‖V‖ * (‖f k‖ * ‖phaseGenerator k‖ ^ (m+1))|
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      calc
        ‖g k‖ * ‖phaseGenerator k‖ ^ m ≤
            (‖phaseGenerator k‖ * ‖V‖ * ‖f k‖) * ‖phaseGenerator k‖ ^ m := by
          simp only [g, norm_mul]
          gcongr
          exact (phaseGenerator k).le_opNorm V
        _ = ‖V‖ * (‖f k‖ * ‖phaseGenerator k‖ ^ (m+1)) := by rw [pow_succ]; ring
    exact ih ((integrable_norm_iff hg).mp (by simpa only [pow_zero, mul_one] using hG 0)) hG

open QG.Scalar.Geometry QG.Canonical.BH.RegularFlow
open private positionWeightedMoments velocityWeightedMoments from QG.Scalar.Geometry.Dirichlet.Fourier
open private inverseReal_double fourierFactor from QG.Scalar.Measurements.Area.Modular.AreaFlux

private theorem phaseGenerator_norm_le (k : Space3) : ‖phaseGenerator k‖ ≤ 2 * ‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  have hp₁ : |p.1| ≤ ‖p‖ := norm_fst_le p
  have hp₂ : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  change ‖Complex.I * (⟪k,p.2⟫_ℝ - ‖k‖ * p.1 : ℝ)‖ ≤ _
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  calc
    ‖⟪k,p.2⟫_ℝ - ‖k‖ * p.1‖ ≤ ‖⟪k,p.2⟫_ℝ‖ + ‖‖k‖ * p.1‖ := norm_sub_le _ _
    _ ≤ ‖k‖ * ‖p‖ + ‖k‖ * ‖p‖ := by
      rw [Real.norm_eq_abs (‖k‖ * p.1), abs_mul, abs_of_nonneg (norm_nonneg k)]
      exact add_le_add ((norm_inner_le_norm k p.2).trans
        (mul_le_mul_of_nonneg_left hp₂ (norm_nonneg k)))
        (mul_le_mul_of_nonneg_left hp₁ (norm_nonneg k))
    _ = 2 * ‖k‖ * ‖p‖ := by ring

private theorem coefficient_moments {v : Amp} (hv : SmoothEnergy v)
    (i : Component) {w : Space3 → ℂ}
    (hW : ∀ n : ℕ, MemLp (moment n (energyFourierWeight (n+2) w)) 2 volume)
    (n : ℕ) :
    Integrable (fun k => ‖w k * v k i‖ * ‖phaseGenerator k‖ ^ n) := by
  have hWeight : energyFourierWeight (n+2) (moment n w) =
      moment n (energyFourierWeight (n+2) w) := by
    funext k
    change (bracket k ^ (n+2))⁻¹ • (‖k‖^n • w k) =
      ‖k‖^n • ((bracket k ^ (n+2))⁻¹ • w k)
    exact smul_comm _ _ _
  have hMem : MemLp (energyFourierWeight (n+2) (moment n w)) 2 volume := hWeight ▸ hW n
  have hPlus := spectrum_integrable (hv (n+2)) hMem 1 i
  have hMinus := spectrum_integrable (hv (n+2)) hMem (-1) i
  have hSingle : Integrable (fun k => moment n w k * v k i) := by
    apply ((hPlus.add hMinus).const_mul (1/2 : ℂ)).congr
    exact .of_forall fun k => by
      simp only [Pi.add_apply, one_smul, neg_smul]
      ring
  have hw : AEStronglyMeasurable (fun k => w k * v k i) volume := by
    have hm : MemLp (energyFourierWeight 2 w) 2 volume := by
      have he : moment 0 (energyFourierWeight 2 w) = energyFourierWeight 2 w :=
        funext fun k => by simp [moment]
      exact he ▸ hW 0
    have h := spectrum_integrable (hv 2) hm (1 : ℝ) i
    have g := spectrum_integrable (hv 2) hm (-1 : ℝ) i
    exact (((h.add g).const_mul (1/2 : ℂ)).congr
      (.of_forall fun k => by simp only [Pi.add_apply, one_smul, neg_smul]; ring)).aestronglyMeasurable
  apply (hSingle.norm.const_mul ((2 : ℝ)^n)).mono
    (hw.norm.mul (phaseGenerator_continuous.norm.pow n).aestronglyMeasurable)
  exact .of_forall fun k => by
    change |‖w k * v k i‖ * ‖phaseGenerator k‖ ^ n| ≤
      |2^n * ‖moment n w k * v k i‖|
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc
      ‖w k * v k i‖ * ‖phaseGenerator k‖ ^ n ≤ ‖w k * v k i‖ * (2 * ‖k‖) ^ n := by
        gcongr
        exact phaseGenerator_norm_le k
      _ = 2^n * ‖moment n w k * v k i‖ := by
        simp only [moment, norm_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) n), mul_pow]
        ring

private theorem coefficient_integrable {v : Amp} (hv : SmoothEnergy v)
    (i : Component) {w : Space3 → ℂ}
    (hW : ∀ n : ℕ, MemLp (moment n (energyFourierWeight (n+2) w)) 2 volume) :
    Integrable (fun k => w k * v k i) := by
  have hMem : MemLp (energyFourierWeight 2 w) 2 volume := by
    have he : moment 0 (energyFourierWeight 2 w) = energyFourierWeight 2 w :=
      funext fun k => by simp [moment]
    exact he ▸ hW 0
  have hPlus := spectrum_integrable (hv 2) hMem 1 i
  have hMinus := spectrum_integrable (hv 2) hMem (-1) i
  exact ((hPlus.add hMinus).const_mul (1/2 : ℂ)).congr
    (.of_forall fun k => by simp only [Pi.add_apply, one_smul, neg_smul]; ring)


private theorem flightRead_slot {v : Amp} (hv : SmoothEnergy v) (i : Component)
    {w : Space3 → ℂ} (hW : ∀ n : ℕ, MemLp (moment n (energyFourierWeight (n+2) w)) 2 volume)
    (σ : ℝ) (hParity : ∀ k, conj (w (-k)) = (σ : ℂ) * w k) (p : Four) :
    inverseReal (fun k => w k * (freeFlight p.1 v k i + σ • realMate (freeFlight p.1 v) k i)) p.2 =
      fourierFactor * (flightRead (fun k => w k * v k i) p).re := by
  let f (k : Space3) := w k * freeFlight p.1 v k i
  have hF : Integrable f := coefficient_integrable (fun n => QG.Scalar.Fields.freeFlight_X p.1 (hv n)) i hW
  have hMate (k : Space3) : w k * (σ • realMate (freeFlight p.1 v) k i) = conj (f (-k)) := by
    simp only [f, map_mul, hParity, realMate, Complex.real_smul]
    ring
  simp_rw [mul_add, hMate]
  rw [inverseReal_double hF]
  unfold inverseReal fourierFactor flightRead
  rw [mul_assoc]
  congr 1
  apply congrArg (fun z : ℂ => (2 * Real.pi) ^ (-3/2 : ℝ) * z.re)
  apply integral_congr_ae
  exact .of_forall fun k => by
    have he : cis ⟪k,p.2⟫_ℝ * Complex.exp (-(Complex.I * (p.1 * ‖k‖ : ℝ))) =
        cis (flightPhase k p) := by
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      change Complex.I * (⟪k,p.2⟫_ℝ : ℂ) + -(Complex.I * (p.1 * ‖k‖ : ℝ)) =
        Complex.I * (↑(⟪k,p.2⟫_ℝ - ‖k‖ * p.1) : ℂ)
      push_cast
      ring
    change cis ⟪k,p.2⟫_ℝ * f k = cis (flightPhase k p) * (w k * v k i)
    rw [← he]
    simp only [f, freeFlight]
    ring

private theorem flat_position_fourier {v : Amp} (hv : SmoothEnergy v) (i : Component) (p : Four) :
    position (freeFlight p.1 v) i p.2 =
      fourierFactor * (flightRead (fun k => positionFourierWeight k * v k i) p).re := by
  have hw : ∀ k : Space3, conj (positionFourierWeight (-k)) = (1 : ℝ) * positionFourierWeight k := by
    intro k
    simp [positionFourierWeight]
  convert flightRead_slot hv i (fun n => positionWeightedMoments (j := n) le_rfl) 1 hw p using 2
  unfold position
  apply congrArg (fun g => inverseReal g p.2)
  funext k
  simp [positionFourierWeight, div_eq_mul_inv, mul_comm]

private theorem flat_velocity_fourier {v : Amp} (hv : SmoothEnergy v) (i : Component) (p : Four) :
    velocity (freeFlight p.1 v) i p.2 =
      fourierFactor * (flightRead (fun k => velocityFourierWeight k * v k i) p).re := by
  have hw : ∀ k : Space3, conj (velocityFourierWeight (-k)) = ((-1 : ℝ) : ℂ) * velocityFourierWeight k := by
    intro k
    simp [velocityFourierWeight]
    ring
  convert flightRead_slot hv i (fun n => velocityWeightedMoments (j := n) le_rfl) (-1) hw p using 2
  unfold velocity
  apply congrArg (fun g => inverseReal g p.2)
  funext k
  simp only [velocityFourierWeight, neg_smul, one_smul]
  ring

/-- Both real slots of the original free flight are jointly smooth
on the complete spacetime of the flat Cauchy pair. -/
theorem flat_freeFlight_spacetime_smooth {v : Amp} (hv : SmoothEnergy v) (i : Component) (n : ℕ) :
    ContDiff ℝ n (fun p : Four => position (freeFlight p.1 v) i p.2) ∧
    ContDiff ℝ n (fun p : Four => velocity (freeFlight p.1 v) i p.2) := by
  constructor
  · simp_rw [flat_position_fourier hv i]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp
      (flightRead_contDiff (coefficient_integrable hv i fun j => positionWeightedMoments (j := j) le_rfl)
        (coefficient_moments hv i fun j => positionWeightedMoments (j := j) le_rfl) n))
  · simp_rw [flat_velocity_fourier hv i]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp
      (flightRead_contDiff (coefficient_integrable hv i fun j => velocityWeightedMoments (j := j) le_rfl)
        (coefficient_moments hv i fun j => velocityWeightedMoments (j := j) le_rfl) n))

/-- The time derivative on the same spacetime is the original momentum slot. -/
theorem flat_freeFlight_position_time {v : Amp} (hv : SmoothEnergy v) (i : Component) (p : Four) :
    d4 (fun q => position (freeFlight q.1 v) i q.2) 0 p =
      velocity (freeFlight p.1 v) i p.2 := by
  let f (k : Space3) := positionFourierWeight k * v k i
  have hf : Integrable f := coefficient_integrable hv i fun n => positionWeightedMoments (j := n) le_rfl
  have hm : Integrable (fun k => ‖f k‖ * ‖phaseGenerator k‖) := by
    simpa only [pow_one] using coefficient_moments hv i
      (fun n => positionWeightedMoments (j := n) le_rfl) 1
  have h := (Complex.reCLM.hasFDerivAt.comp p (flightRead_hasFDerivAt hf hm p)).const_mul fourierFactor
  rw [d4, funext (flat_position_fourier hv i)]
  change fderiv ℝ (fun q => fourierFactor * (Complex.reCLM ∘ flightRead f) q) p (unit4 0) = _
  rw [h.fderiv, flat_velocity_fourier hv i]
  change fourierFactor * Complex.reCLM
      ((∫ k, f k • (cis (flightPhase k p) • phaseGenerator k)) (unit4 0)) = _
  rw [← (flightRead_hasFDerivAt hf hm p).fderiv, flightRead_fderiv hf hm]
  congr 1
  apply congrArg Complex.re
  unfold flightRead
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hθ : flightPhase k (unit4 0) = -‖k‖ := by simp [flightPhase, unit4]
  simp only [phaseGenerator, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, hθ, f, positionFourierWeight, velocityFourierWeight,
    Complex.ofReal_neg, Complex.ofReal_mul]
  field_simp

end QG.Scalar.Laboratory
