import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierProjectedEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowMultipliers
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierEnvelopeSobolev

/-! Uniform weighted forcing costs for the signed Duhamel integral. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def rescaledCutWeight (ε : ℝ) (m n : ℕ) : PhaseFrequency → ℂ :=
  (cylinderCutSet n).indicator fun p => (((1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^m : ℝ) : ℂ)

private theorem rescaledCutWeight_measurable (ε : ℝ) (m n : ℕ) :
    Measurable (rescaledCutWeight ε m n) := by
  apply Measurable.indicator _ (cylinderCutSet_measurable n)
  apply measurable_from_prod_countable_right
  intro l
  exact (show Continuous (fun k : Space3 => (((1 + (l : ℝ)^2 + ε^2 * ‖k‖^2)^m : ℝ) : ℂ)) by
    fun_prop).measurable

private theorem rescaledCutWeight_bound (ε : ℝ) (m n : ℕ) (p : PhaseFrequency) :
    ‖rescaledCutWeight ε m n p‖ ≤ (1 + (n : ℝ)^2 + ε^2 * (n : ℝ)^2)^m := by
  classical
  by_cases hp : p ∈ cylinderCutSet n
  · have hl : |(p.1 : ℝ)| ≤ n := hp.1
    have hk : ‖p.2‖ ≤ n := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
    rw [rescaledCutWeight, indicator_of_mem hp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    apply pow_le_pow_left₀ (by positivity)
    have hl' : (p.1 : ℝ)^2 ≤ (n : ℝ)^2 := sq_le_sq.mpr (by simpa using hl)
    exact add_le_add (add_le_add_right hl' _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hk _) (sq_nonneg _))
  · simp only [rescaledCutWeight, indicator_of_notMem hp, norm_zero]
    positivity

/-- The rescaled configuration norm operator, bounded at each fixed
cutoff and equal to multiplication by the original envelope weight there. -/
def cylinderCutRescaledWeight (ε : ℝ) (m n : ℕ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderMultiplier (rescaledCutWeight_measurable ε m n) (rescaledCutWeight_bound ε m n)

private theorem enorm_cylinderCutRescaledWeight (ε : ℝ) (m n : ℕ) (v : CylinderL2) :
    ‖cylinderCutRescaledWeight ε m n v‖ₑ =
      eLpNorm (fun p => rescaledCutWeight ε m n p * v p) 2 phaseFrequencyMeasure := by
  rw [Lp.enorm_def]
  exact eLpNorm_congr_ae (cylinderMultiplier_ae _ _ _)

private theorem rescaledCutWeight_eLpNorm_le (ε : ℝ) (m n : ℕ)
    (v : PhaseFrequency → ℂ) (hv : Measurable v) :
    eLpNorm (fun p => rescaledCutWeight ε m n p * v p) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderRescaledMode ε m (fun l k => v (l,k))) 2 phaseFrequencyMeasure := by
  apply eLpNorm_mono_ae ((rescaledCutWeight_measurable ε m n).mul hv).aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  classical
  change ‖rescaledCutWeight ε m n p * v p‖ ≤
    ‖(((1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^m : ℝ) : ℂ) * v p‖
  by_cases hp : p ∈ cylinderCutSet n
  · simp [rescaledCutWeight, hp]
  · rw [rescaledCutWeight, indicator_of_notMem hp, zero_mul, norm_zero]
    exact norm_nonneg _

theorem enorm_cylinderCutRescaledWeight_sine_derivative_le (ε : ℝ) (m n : ℕ)
    (Q t : ℝ) (i : Axis) (g : CylinderL2) :
    ‖cylinderCutRescaledWeight ε m n (cylinderCutWaveSine Q n t (cylinderCutDerivative Q n i g))‖ₑ ≤
      eLpNorm (cylinderRescaledMode ε m (fun l k => g (l,k))) 2 phaseFrequencyMeasure := by
  rw [enorm_cylinderCutRescaledWeight]
  exact (eLpNorm_cylinderCutWaveSine_derivative_le Q n t i _
    (rescaledCutWeight_measurable ε m n) g).trans
    (rescaledCutWeight_eLpNorm_le ε m n g (Lp.stronglyMeasurable g).measurable)

theorem enorm_cylinderCutRescaledWeight_sine_le (ε : ℝ) (m n : ℕ)
    (Q t : ℝ) (g : CylinderL2) :
    ‖cylinderCutRescaledWeight ε m n (cylinderCutWaveSine Q n t g)‖ₑ ≤
      ENNReal.ofReal (1 + |t|) *
        eLpNorm (cylinderRescaledMode ε m (fun l k => carrierDividedMode Q (fun a b => g (a,b)) l k))
          2 phaseFrequencyMeasure := by
  rw [enorm_cylinderCutRescaledWeight]
  refine (eLpNorm_cylinderCutWaveSine_le Q n t _ (rescaledCutWeight_measurable ε m n) g).trans ?_
  apply mul_le_mul' le_rfl
  apply rescaledCutWeight_eLpNorm_le ε m n
  apply measurable_from_prod_countable_right
  exact carrierDividedMode_measurable Q (fun l =>
    (Lp.stronglyMeasurable g).measurable.comp (measurable_const.prodMk measurable_id))

/-- The rescaled weighted Duhamel configuration cost sums the flux
norms and the inverse-bracket remainder norm without a cutoff factor.
The bound uses the unsigned segment from the entrance to the terminal
time, so it holds on both sides of the entrance. -/
theorem norm_cylinderCutRescaledWeight_integral_wave_le (ε : ℝ) (m n : ℕ) (Q t : ℝ)
    (G : Axis → Index → ℝ → CylinderL2) (F : ℝ → CylinderL2)
    (g : Axis → Index → ℝ → ℝ) (f : ℝ → ℝ)
    (hG : ∀ i b, ContinuousOn (G i b) (uIcc 0 t))
    (hF : ContinuousOn F (uIcc 0 t))
    (hg : ∀ i b, ContinuousOn (g i b) (uIcc 0 t))
    (hf : ContinuousOn f (uIcc 0 t))
    (hgp : ∀ x ∈ uIcc 0 t, ∀ i b, 0 ≤ g i b x ∧
      eLpNorm (cylinderRescaledMode ε m (fun l k => G i b x (l,k))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal (g i b x))
    (hfp : ∀ x ∈ uIcc 0 t, 0 ≤ f x ∧
      eLpNorm (cylinderRescaledMode ε m (fun l k => carrierDividedMode Q (fun a b => F x (a,b)) l k))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (f x)) :
    ‖cylinderCutRescaledWeight ε m n (∫ x in (0 : ℝ)..t,
        cylinderCutWaveSine Q n (t-x) ((∑ i : Axis, ∑ b : Index, cylinderCutDerivative Q n i (G i b x)) + F x))‖ ≤
      ∫ x in uIoc 0 t, (∑ i : Axis, ∑ b : Index, g i b x) + (1 + |t|) * f x := by
  let W := cylinderCutRescaledWeight ε m n
  let D := cylinderCutDerivative Q n
  let S := cylinderCutWaveSine Q n
  let Z (x : ℝ) := S (t-x) ((∑ i : Axis, ∑ b : Index, D i (G i b x)) + F x)
  have hZ : ContinuousOn Z (uIcc 0 t) := by
    have hS : Continuous S := continuous_iff_continuousAt.mpr fun x =>
      (cylinderCutWaveSine_hasDerivAt Q n x).continuousAt
    refine (hS.comp (continuous_const.sub continuous_id)).continuousOn.clm_apply ?_
    refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun b _ => ?_).add hF
    exact (D i).continuous.comp_continuousOn (hG i b)
  have hRight : ContinuousOn (fun x => (∑ i : Axis, ∑ b : Index, g i b x) + (1 + |t|) * f x) (uIcc 0 t) :=
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun b _ => hg i b).add
      (continuousOn_const.mul hf)
  change ‖W (∫ x in (0 : ℝ)..t, Z x)‖ ≤ _
  have hW : W (∫ x in (0 : ℝ)..t, Z x) = ∫ x in (0 : ℝ)..t, W (Z x) :=
    ((W.restrictScalars ℝ).intervalIntegral_comp_comm hZ.intervalIntegrable).symm
  rw [hW]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  apply setIntegral_mono_on
    ((W.continuous.comp_continuousOn hZ).norm.integrableOn_compact isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
    ((hRight.integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc) measurableSet_uIoc
  intro x hx
  have hx' := uIoc_subset_uIcc hx
  have hb (i : Axis) (b : Index) : ‖W (S (t-x) (D i (G i b x)))‖ ≤ g i b x := by
    rw [← ENNReal.ofReal_le_ofReal_iff (hgp x hx' i b).1, ofReal_norm]
    exact (enorm_cylinderCutRescaledWeight_sine_derivative_le ε m n Q (t-x) i (G i b x)).trans
      (hgp x hx' i b).2
  have hfx : ‖W (S (t-x) (F x))‖ ≤ (1 + |t|) * f x := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (hfp x hx').1), ofReal_norm,
      ENNReal.ofReal_mul (by positivity)]
    apply (enorm_cylinderCutRescaledWeight_sine_le ε m n Q (t-x) (F x)).trans
    have ht : |t-x| ≤ |t| := by
      simpa only [sub_zero] using abs_sub_right_of_mem_uIcc hx'
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (add_le_add_right ht _)) (hfp x hx').2
  change ‖W (Z x)‖ ≤ _
  simp only [Z, map_add, map_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ hfx)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hb i b))


open private cylinderCutWaveCos_ae cutRadialSymbol
  from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave

private theorem rescaledCylinder_le_ordinary {ε : ℝ} (hε : |ε| ≤ 1) (m : ℕ)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderWeightedMode m f) 2 phaseFrequencyMeasure := by
  apply eLpNorm_mono (cylinderRescaledMode_measurable ε m hf).aestronglyMeasurable
  intro p
  simp only [cylinderRescaledMode, cylinderWeightedMode, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hε₂ : ε ^ 2 ≤ 1 := by
    simpa using (sq_le_sq (a := ε) (b := (1 : ℝ))).mpr (by simpa using hε)
  gcongr
  exact mul_le_of_le_one_left (sq_nonneg ‖p.2‖) hε₂

private theorem enorm_cylinderCutRescaledWeight_cos_sub_le (ε : ℝ) (m n : ℕ)
    (Q t : ℝ) (g : CylinderL2) :
    ‖cylinderCutRescaledWeight ε m n
      (cylinderCutWaveCos Q n t (cylinderCut n g) - cylinderCut n g)‖ₑ ≤
      2 * eLpNorm (cylinderRescaledMode ε m (fun l k => g (l,k))) 2 phaseFrequencyMeasure := by
  rw [enorm_cylinderCutRescaledWeight]
  refine le_trans ?_ (mul_le_mul_right (rescaledCutWeight_eLpNorm_le ε m n g
    (Lp.stronglyMeasurable g).measurable) _)
  have htwo : ‖(2 : ℝ)‖ₑ = (2 : ℝ≥0∞) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
    norm_num
  let f (p : PhaseFrequency) := rescaledCutWeight ε m n p * g p
  have he : eLpNorm ((2 : ℝ) • f) 2 phaseFrequencyMeasure =
      2 * eLpNorm f 2 phaseFrequencyMeasure := by rw [eLpNorm_const_smul, htwo]
  refine le_trans ?_ he.le
  apply eLpNorm_mono_ae ((rescaledCutWeight_measurable ε m n).mul
    (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
  filter_upwards [cylinderCutWaveCos_ae Q n t (cylinderCut n g),
    cylinderCut_ae n g, Lp.coeFn_sub (cylinderCutWaveCos Q n t (cylinderCut n g))
      (cylinderCut n g)] with p hc hg hs
  change ‖rescaledCutWeight ε m n p *
    (cylinderCutWaveCos Q n t (cylinderCut n g) - cylinderCut n g) p‖ ≤
      ‖(2 : ℝ) • (rescaledCutWeight ε m n p * g p)‖
  rw [hs]
  change ‖rescaledCutWeight ε m n p *
    (cylinderCutWaveCos Q n t (cylinderCut n g) p - cylinderCut n g p)‖ ≤ _
  rw [hc, hg]
  classical
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [cutRadialSymbol, indicator_of_mem hp, norm_mul, norm_smul]
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb : ‖((Real.cos (‖shiftedFrequency Q p.1 p.2‖ * t) : ℝ) : ℂ) - 1‖ ≤ 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hcos := Real.abs_cos_le_one (‖shiftedFrequency Q p.1 p.2‖ * t)
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
    calc
      _ ≤ ‖rescaledCutWeight ε m n p‖ * (2 * ‖g p‖) := by
        rw [show (↑(Real.cos (‖shiftedFrequency Q p.1 p.2‖ * t)) : ℂ) * g p - g p =
          (↑(Real.cos (‖shiftedFrequency Q p.1 p.2‖ * t)) - 1) * g p by ring, norm_mul]
        gcongr
      _ = _ := by ring
  · simp [cutRadialSymbol, hp]
    positivity

private theorem enorm_cylinderCutRescaledWeight_sine_cut_le (ε : ℝ) (m n : ℕ)
    (Q t : ℝ) (g : CylinderL2) :
    ‖cylinderCutRescaledWeight ε m n (cylinderCutWaveSine Q n t (cylinderCut n g))‖ₑ ≤
      ENNReal.ofReal (1 + |t|) *
        eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q (fun l k => g (l,k))))
          2 phaseFrequencyMeasure := by
  apply (enorm_cylinderCutRescaledWeight_sine_le ε m n Q t (cylinderCut n g)).trans
  apply mul_le_mul' le_rfl
  apply eLpNorm_mono_ae (cylinderRescaledMode_measurable ε m
    (carrierDividedMode_measurable Q (fun l =>
      (Lp.stronglyMeasurable _).measurable.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  filter_upwards [cylinderCut_ae n g] with p hp
  change ‖cylinderRescaledMode ε m (carrierDividedMode Q (fun l k => cylinderCut n g (l,k))) p‖ ≤ _
  simp only [cylinderRescaledMode, carrierDividedMode, hp]
  classical
  by_cases h : p ∈ cylinderCutSet n
  · simp [indicator_of_mem h]
  · simp only [indicator_of_notMem h, mul_zero, norm_zero, norm_nonneg]

/-- For the actual compactly localized entrance both homogeneous terms in
the increment have their quadratic price from the order-45 graph. No
negative shifted moment is imposed on the position. -/
theorem enorm_cylinderCutRescaledWeight_homogeneous_le {ε : ℝ} (hε : |ε| ≤ 1)
    {m : ℕ} (hm : m ≤ 22) (n : ℕ) (Q t : ℝ) (z v : CylinderL2)
    {V G : ModeDensity} (hV : ∀ l, Measurable (V l)) (hG : ∀ l, Measurable (G l))
    (hz : ⇑z =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2)
    (hv : ⇑v =ᵐ[phaseFrequencyMeasure] fun p => G p.1 p.2)
    (B₀ B₁ : ℝ≥0∞) (hB₀ : modeSourceNorm 45 2 V ≤ B₀) (hB₁ : CarrierSlowBound Q 2 G B₁) :
    ‖cylinderCutRescaledWeight ε m n (cylinderCutWaveCos Q n t (cylinderCut n z) -
      cylinderCut n z + cylinderCutWaveSine Q n t (cylinderCut n v))‖ₑ ≤
        2 * B₀ + ENNReal.ofReal (1 + |t|) * B₁ := by
  have hz' : cylinderRescaledMode ε m (fun l k => z (l,k)) =ᵐ[phaseFrequencyMeasure]
      cylinderRescaledMode ε m V := hz.mono fun p hp => by simp [cylinderRescaledMode, hp]
  have hv' : cylinderRescaledMode ε m (carrierDividedMode Q (fun l k => v (l,k))) =ᵐ[phaseFrequencyMeasure]
      cylinderRescaledMode ε m (carrierDividedMode Q G) :=
    hv.mono fun p hp => by simp [cylinderRescaledMode, carrierDividedMode, hp]
  have horder : 2 * m ≤ 45 := by omega
  have hcost (f : ModeDensity) (hf : ∀ l, Measurable (f l)) :
      eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure ≤ modeSourceNorm 45 2 f :=
    (rescaledCylinder_le_ordinary hε m hf).trans
      ((cylinderL2_le_modeSourceNorm_two m hf).trans (modeSourceNorm_order_mono horder 2 f))
  rw [map_add]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (enorm_cylinderCutRescaledWeight_cos_sub_le ε m n Q t z).trans
      (mul_le_mul_right ((eLpNorm_congr_ae hz').le.trans ((hcost V hV).trans hB₀)) _)
  · exact (enorm_cylinderCutRescaledWeight_sine_cut_le ε m n Q t v).trans
      (mul_le_mul_right ((eLpNorm_congr_ae hv').le.trans
        ((hcost _ (carrierDividedMode_measurable Q hG)).trans (carrierSlowBound_iff.mp hB₁).1)) _)


/-- Actual principal perturbation times the compatible first rate. -/
def cylinderConfigurationFlux {c : Constants} (P : ReducedTaylorData c)
    (s n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (j : ReducedComponent) (i : Axis) (b : Index) : CylinderL2 :=
  cylinderConvolution
    (normalizedCylinderCoefficient s (coefficientTail P s (configurationSources s n a u) (.inl (i,b))))
    (cylinderCut n (u (.inr (b,j))))

/-- The undifferentiated forcing, including the time-block compression
defect. Its expanded expression follows from the exact divergence identity. -/
def cylinderConfigurationRemainder {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent) : CylinderL2 :=
  cylinderCompressedWaveForcing P M s n Q a u j -
    ∑ i : Axis, ∑ b : Index, cylinderCutDerivative Q n i
      (cylinderConfigurationFlux P s n a u j i b)

open private contDiffAt_configurationSources
  from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow

private theorem continuousAt_cylinderConfigurationFlux {c : Constants} (P : ReducedTaylorData c)
    (s n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (h : P.Fits s (configurationSources s n a u))
    (j : ReducedComponent) (i : Axis) (b : Index) :
    ContinuousAt (fun v => cylinderConfigurationFlux P s n a v j i b) u := by
  let k : ReducedCoefficient := .inl (i,b)
  have hc : ContinuousAt (fun v => coefficientTail P s (configurationSources s n a v) k) u := by
    have ht := (sourceTaylorSum_smooth_and_density s (P.series k)
      (configurationSources s n a u) (P.inner_pos k)
      ((P.inner_lt k).trans_le (P.hasSeries k).r_le) (h k)).1
    exact ht.continuousAt.comp (contDiffAt_configurationSources s n a u).continuousAt
  exact ((cylinderConvolution.continuous.continuousAt.comp
    ((normalizedCylinderCoefficient s).continuous.continuousAt.comp hc)).clm_apply
      ((cylinderCut n).continuous.continuousAt.comp (continuousAt_apply (Sum.inr (b,j) : ReducedState) u)))

/-- The signed configuration estimate on an actual compressed trajectory.
The only forcing prices are those of the principal flux and of the
inverse-shifted-bracket remainder. The homogeneous terms use the same
initial densities and are uniformly quadratic for the localized entrance. -/
theorem enorm_cylinderConfigurationIncrement_le {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) {ε : ℝ} (hε : |ε| ≤ 1) {m : ℕ} (hm : m ≤ 22)
    (Q t : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    (j : ReducedComponent) (z v : CylinderL2) {V G : ModeDensity}
    (hV : ∀ l, Measurable (V l)) (hG : ∀ l, Measurable (G l))
    (hz : ⇑z =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2)
    (hv : ⇑v =ᵐ[phaseFrequencyMeasure] fun p => G p.1 p.2)
    (B₀ B₁ : ℝ≥0∞) (hB₀ : modeSourceNorm 45 2 V ≤ B₀) (hB₁ : CarrierSlowBound Q 2 G B₁)
    (hu : ContinuousOn u (uIcc 0 t))
    (hFit : ∀ x ∈ uIcc 0 t, P.Fits s (configurationSources s n a (u x)) ∧
      M.Fits s (configurationSources s n a (u x)) ∧
      ‖cylinderMassSource M s (configurationSources s n a (u x))‖ < 1)
    (hDu : cylinderCut n z + u t (.inl j) =
      cylinderCutWaveCos Q n t (cylinderCut n z) + cylinderCutWaveSine Q n t (cylinderCut n v) +
      ∫ x in 0..t, cylinderCutWaveSine Q n (t-x) (cylinderCompressedWaveForcing P M s n Q a (u x) j))
    (g : Axis → Index → ℝ → ℝ) (f : ℝ → ℝ)
    (hg : ∀ i b, ContinuousOn (g i b) (uIcc 0 t)) (hf : ContinuousOn f (uIcc 0 t))
    (hgp : ∀ x ∈ uIcc 0 t, ∀ i b, 0 ≤ g i b x ∧
      eLpNorm (cylinderRescaledMode ε m
        (fun l k => cylinderConfigurationFlux P s n a (u x) j i b (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (g i b x))
    (hfp : ∀ x ∈ uIcc 0 t, 0 ≤ f x ∧
      eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q
        (fun l k => cylinderConfigurationRemainder P M s n Q a (u x) j (l,k))))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (f x)) :
    ‖cylinderCutRescaledWeight ε m n (u t (.inl j))‖ₑ ≤
      (2 * B₀ + ENNReal.ofReal (1 + |t|) * B₁) +
        ENNReal.ofReal (∫ x in uIoc 0 t, (∑ i : Axis, ∑ b : Index, g i b x) + (1 + |t|) * f x) := by
  let W := cylinderCutRescaledWeight ε m n
  let S := cylinderCutWaveSine Q n t
  let C := cylinderCutWaveCos Q n t
  let F (x : ℝ) := cylinderCompressedWaveForcing P M s n Q a (u x) j
  let L (i : Axis) (b : Index) (x : ℝ) := cylinderConfigurationFlux P s n a (u x) j i b
  let R (x : ℝ) := cylinderConfigurationRemainder P M s n Q a (u x) j
  have hL (i : Axis) (b : Index) : ContinuousOn (L i b) (uIcc 0 t) := by
    intro x hx
    exact (continuousAt_cylinderConfigurationFlux P s n a (u x) (hFit x hx).1 j i b).comp_continuousWithinAt
      (hu x hx)
  have hR : ContinuousOn R (uIcc 0 t) := by
    have hF : ContinuousOn F (uIcc 0 t) := by
      intro x hx
      have h := hFit x hx
      exact (continuousWithinAt_pi.mp ((contDiffAt_cylinderCompressedField P M s n Q a
        h.1 h.2.1 h.2.2).continuousAt.comp_continuousWithinAt (hu x hx)) _).sub
        ((continuousOn_finsetSum _ fun i _ =>
          (cylinderCutDerivative Q n i).continuous.comp_continuousOn
            (continuousOn_pi.mp hu _)) x hx)
    exact hF.sub (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun b _ =>
        (cylinderCutDerivative Q n i).continuous.comp_continuousOn (hL i b))
  have hSplit (x : ℝ) : F x =
      (∑ i : Axis, ∑ b : Index, cylinderCutDerivative Q n i (L i b x)) + R x := by
    simp [R, L, F, cylinderConfigurationRemainder]
  let J := ∫ x in (0 : ℝ)..t, cylinderCutWaveSine Q n (t-x)
    ((∑ i : Axis, ∑ b : Index, cylinderCutDerivative Q n i (L i b x)) + R x)
  have hIncr : u t (.inl j) = (C (cylinderCut n z) - cylinderCut n z + S (cylinderCut n v)) + J := by
    have he : cylinderCut n z + u t (.inl j) = C (cylinderCut n z) + S (cylinderCut n v) + J := by
      simpa only [C, S, J, ← hSplit] using hDu
    rw [← add_left_cancel_iff (a := cylinderCut n z), he]
    abel
  rw [hIncr, map_add]
  refine (enorm_add_le _ _).trans (add_le_add
    (enorm_cylinderCutRescaledWeight_homogeneous_le hε hm n Q t z v hV hG hz hv B₀ B₁ hB₀ hB₁) ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    (norm_cylinderCutRescaledWeight_integral_wave_le ε m n Q t L R g f hL hR hg hf hgp hfp)

end QG.Scalar.Geometry.AuxiliaryPrice
