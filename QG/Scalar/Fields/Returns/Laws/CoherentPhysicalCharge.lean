import QG.Scalar.Fields.Returns.Laws.CoherentCenteredCharge
import QG.Scalar.Fields.Returns.Laws.ChargeGaussian
import QG.Scalar.Fields.Returns.Closing.LargeReturnDomains
import QG.Scalar.Fields.Returns.Closing.LargeReturnMoments
import QG.Scalar.Geometry.Spacetime.GaugeCalculus

/-! Bounds in the original physical charge resolution for the ordinary coherent comparison. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

private theorem continuous_chargeCoord (i : Index) : Continuous (fun p : Four => at4 p i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j).comp continuous_snd

private theorem coord_quantum (c : Constants) (i : Index) :
    Continuous (fun k => at4 (quantum c k) i) := by
  apply (continuous_chargeCoord i).comp
  unfold quantum nullVec
  fun_prop

private theorem norm_coord (p : Four) (i : Index) : ‖at4 p i‖ ≤ ‖p‖ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact norm_fst_le p
  · exact (PiLp.norm_apply_le p.2 j).trans (norm_snd_le p)

private theorem norm_quantum (c : Constants) (k : Space3) : ‖quantum c k‖ = c.hbar * ‖k‖ := by
  unfold quantum nullVec
  rw [norm_smul, Real.norm_of_nonneg c.quantum.le, Prod.norm_def, norm_norm, max_self]

private theorem at4_linear (i : Index) (p q : Four) (a : ℝ) :
    at4 (a • (p - q)) i = a * (at4 p i - at4 q i) := by
  refine Fin.cases rfl (fun j => ?_) i
  rfl

private theorem at4_sub (i : Index) (p q : Four) :
    at4 (p - q) i = at4 p i - at4 q i := by
  refine Fin.cases rfl (fun j => ?_) i
  rfl

private theorem at4_smul (i : Index) (p : Four) (a : ℝ) :
    at4 (a • p) i = a * at4 p i := by
  refine Fin.cases rfl (fun j => ?_) i
  rfl

private theorem dot4_coord (i : Index) (u : ℝ) (p : Four) :
    dot4 (u • unit4 i) p = u * at4 p i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [at4, unit4, dot4]
  · simp [at4, unit4, dot4, axis, real_inner_smul_left, EuclideanSpace.inner_single_left]

private theorem sqAmp_nonneg (r : Amp) (k : Space3) : 0 ≤ ScalarModel.sq r k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sqAmp_integrable {r : Amp} (hr : Amplitude r) : Integrable (ScalarModel.sq r) volume :=
  integrable_finsetSum _ fun i _ => sqInt (hr.1 i)

private theorem sqAmp_weight (c : Constants) (r : Amp) (m : ℕ) (k : Space3) :
    ScalarModel.sq (xWeight m (toEnergy c r)) k = bracket k ^ (2*m) * (c.hbar * ‖k‖) * ScalarModel.sq r k := by
  simp only [ScalarModel.sq, xWeight, toEnergy, weightedAmp, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _) m), mul_pow,
    Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.mul_comm 2 m, pow_mul]
  ring

private theorem jump_integrable (c : Constants) {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) (i : Index) (m : ℕ) :
    Integrable (fun k => ‖at4 (quantum c k) i‖ ^ m * ScalarModel.sq r k) volume := by
  let w := xWeight m (toEnergy c r)
  have hI := ((sqAmp_integrable hr).add ((sqAmp_integrable (he m)).const_mul c.hbar⁻¹)).const_mul (c.hbar^m)
  refine hI.mono' (((coord_quantum c i).norm.pow _).aestronglyMeasurable.mul
    (sqAmp_integrable hr).aestronglyMeasurable) (ae_of_all _ fun k => ?_)
  change ‖‖at4 (quantum c k) i‖ ^ m * ScalarModel.sq r k‖ ≤
    c.hbar^m * (ScalarModel.sq r k + c.hbar⁻¹ * ScalarModel.sq w k)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sqAmp_nonneg r k))]
  have hcoord := (norm_coord (quantum c k) i).trans_eq (norm_quantum c k)
  have hbound : ‖k‖ ^ m ≤ 1 + ‖k‖ * bracket k ^ (2*m) := by
    by_cases hk : ‖k‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg _) hk).trans (le_add_of_nonneg_right (by
        exact mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)))
    · have hb : ‖k‖ ≤ bracket k :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
      have hb₁ : 1 ≤ bracket k := (le_of_not_ge hk).trans hb
      have hbm := pow_le_pow_right₀ hb₁ (by omega : m ≤ 2*m)
      exact ((pow_le_pow_left₀ (norm_nonneg _) hb m).trans
        (hbm.trans (le_mul_of_one_le_left (pow_nonneg (Real.sqrt_nonneg _) _) (le_of_not_ge hk)))).trans
          (le_add_of_nonneg_left zero_le_one)
  dsimp only [w]
  rw [sqAmp_weight, show c.hbar⁻¹ *
      (bracket k ^ (2*m) * (c.hbar * ‖k‖) * ScalarModel.sq r k) =
       ‖k‖ * bracket k ^ (2*m) * ScalarModel.sq r k by field_simp [c.quantum.ne']]
  calc
    _ ≤ (c.hbar * ‖k‖) ^ m * ScalarModel.sq r k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcoord _) (sqAmp_nonneg r k)
    _ = c.hbar ^ m * (‖k‖ ^ m * ScalarModel.sq r k) := by rw [mul_pow, mul_assoc]
    _ ≤ c.hbar ^ m * ((1 + ‖k‖ * bracket k ^ (2*m)) * ScalarModel.sq r k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound (sqAmp_nonneg r k)) (by
        exact pow_nonneg c.quantum.le _)
    _ = _ := by ring

private theorem memLp_of_integrable_norm_pow {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → E}
    (hf : AEStronglyMeasurable f μ) (m : ℕ)
    (h : Integrable (fun z => ‖f z‖ ^ m) μ) : MemLp f m μ := by
  by_cases hm : m = 0
  · subst m
    simpa only [Nat.cast_zero] using (memLp_zero_iff_aestronglyMeasurable.mpr hf)
  · apply (integrable_norm_rpow_iff hf (by exact_mod_cast hm) (by simp)).mp
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using h

private def jumpMeasure (c : Constants) (r : Amp) (i : Index) : Measure ℝ :=
  (volume.withDensity fun k => ENNReal.ofReal (ScalarModel.sq r k)).map (fun k => at4 (quantum c k) i)

private theorem finite_jumpMeasure (c : Constants) {r : Amp} (hr : Amplitude r) (i : Index) :
    IsFiniteMeasure (jumpMeasure c r i) := by
  let _ : IsFiniteMeasure (volume.withDensity fun k => ENNReal.ofReal (ScalarModel.sq r k)) :=
    isFiniteMeasure_withDensity_ofReal (sqAmp_integrable hr).hasFiniteIntegral
  exact Measure.isFiniteMeasure_map _ _

private theorem jumpMeasure_integrable_map (c : Constants) {r : Amp} (hr : Amplitude r)
    (i : Index) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f)
    (hi : Integrable (fun k => ScalarModel.sq r k • f (at4 (quantum c k) i)) volume) :
    Integrable f (jumpMeasure c r i) := by
  apply (integrable_map_measure hf.aestronglyMeasurable (coord_quantum c i).measurable.aemeasurable).mpr
  refine (integrable_withDensity_iff_integrable_smul₀'
    (sqAmp_integrable hr).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr ?_
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (sqAmp_nonneg _ _)] using hi

private theorem jumpMeasure_integral (c : Constants) {r : Amp} (hr : Amplitude r)
    (i : Index) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) :
    (∫ z, f z ∂jumpMeasure c r i) = ∫ k, ScalarModel.sq r k • f (at4 (quantum c k) i) := by
  rw [jumpMeasure, integral_map (coord_quantum c i).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      (sqAmp_integrable hr).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sqAmp_nonneg _ _)]

private theorem jumpMeasure_memLp (c : Constants) {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) (i : Index) (m : ℕ) : MemLp id m (jumpMeasure c r i) := by
  let _ := finite_jumpMeasure c hr i
  apply memLp_of_integrable_norm_pow continuous_id.aestronglyMeasurable
  apply jumpMeasure_integrable_map c hr i (show Continuous (fun z : ℝ => ‖z‖ ^ m) from continuous_norm.pow m)
  simpa only [smul_eq_mul, mul_comm] using jump_integrable c hr he i m

private theorem meanCharge_integrable (c : Constants) {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) :
    Integrable (fun k => ScalarModel.sq r k • quantum c k) volume := by
  refine (integrable_finsetSum _ (fun j (_ : j ∈ (Finset.univ : Finset Index)) =>
    jump_integrable c hr he j 1)).mono' ?_ ?_
  · unfold quantum nullVec
    exact (sqAmp_integrable hr).aestronglyMeasurable.smul (by fun_prop)
  · exact ae_of_all _ fun k => by
      rw [norm_smul, Real.norm_of_nonneg (sqAmp_nonneg r k), norm_quantum]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j : Index =>
        ‖at4 (quantum c k) j‖ ^ 1 * ScalarModel.sq r k) (fun j _ => mul_nonneg (by positivity) (sqAmp_nonneg r k))
        (Finset.mem_univ (0 : Index)))
      simp [at4, quantum, nullVec, Real.norm_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)),
        mul_comm]

private theorem jumpMeasure_mean (c : Constants) {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) (i : Index) :
    (∫ z, z ∂jumpMeasure c r i) = at4 (meanCharge c r) i := by
  rw [jumpMeasure_integral c hr i (f := fun z : ℝ => z) continuous_id, meanCharge]
  let F := QG.Scalar.Geometry.Gauge.coordinate i
  have hF (p : Four) : F p = at4 p i := QG.Scalar.Geometry.Gauge.coordinate_apply i p
  simp_rw [← hF]
  rw [← F.integral_comp_comm (meanCharge_integrable c hr he)]
  exact integral_congr_ae (ae_of_all _ fun k => (map_smul F _ _).symm)

private def coherentProjected (c : Constants) {H : Hilbert} (S : Sectors H)
    (r : Amp) (i : Index) (s : ℝ) : Measure ℝ :=
  (poissonLaw c S r s).map (fun p => s⁻¹ * (at4 p i - s^2 * at4 (meanCharge c r) i))

private theorem coherentProjected_char (c : Constants) {H : Hilbert} (S : Sectors H)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) (i : Index) (s t : ℝ) :
    charFun (coherentProjected c S r i s) t =
      Complex.exp (centeredPoissonExponent (jumpMeasure c r i) s t) := by
  let ρ := jumpMeasure c r i
  let _ := finite_jumpMeasure c hr i
  let q := s⁻¹ * t
  let μ := poissonLaw c S r s
  let _ := poissonLaw_probability c S r s
  have hq : Measurable (fun p : Four => s⁻¹ * (at4 p i - s^2 * at4 (meanCharge c r) i)) :=
    (continuous_const.mul ((continuous_chargeCoord i).sub continuous_const)).measurable
  rw [coherentProjected, charFun_apply_real, integral_map hq.aemeasurable (by fun_prop)]
  have hfun (p : Four) :
      Complex.exp ((t : ℂ) * ((s⁻¹ * (at4 p i - s^2 * at4 (meanCharge c r) i) : ℝ) : ℂ) * Complex.I) =
        cis (dot4 (q • unit4 i) p) * Complex.exp ((- (q * (s^2 * at4 (meanCharge c r) i)) : ℝ) * Complex.I) := by
    rw [dot4_coord, cis, ← Complex.exp_add]
    congr 1
    dsimp only [q]
    push_cast
    ring
  simp_rw [hfun, integral_mul_const]
  change characteristic μ (q • unit4 i) * _ = _
  rw [show μ = poissonLaw c S r s from rfl, poissonLaw_characteristic c S hr, ← Complex.exp_add]
  simp_rw [dot4_coord]
  congr 1
  have hρchar : charFun ρ q - (ρ.real Set.univ : ℂ) =
      ∫ k, (cis (q * at4 (quantum c k) i) - 1) * ScalarModel.sq r k := by
    have hM : (ρ.real Set.univ : ℂ) = ∫ z : ℝ, (1 : ℂ) ∂ρ := by simp
    rw [hM, charFun_apply_real, ← integral_sub]
    · rw [jumpMeasure_integral c hr i (show Continuous (fun z : ℝ =>
          Complex.exp ((q : ℂ) * (z : ℂ) * Complex.I) - 1) by fun_prop)]
      apply integral_congr_ae
      exact ae_of_all _ fun k => by simp [cis, mul_comm, Complex.real_smul]
    · exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    · exact integrable_const _
  change (s^2 : ℝ) * (∫ k, (cis (q * at4 (quantum c k) i) - 1) * ScalarModel.sq r k) +
      (-(q * (s^2 * at4 (meanCharge c r) i)) : ℝ) * Complex.I = _
  rw [← hρchar, centeredPoissonExponent, jumpMeasure_mean c hr he i]
  change _ = (s^2 : ℝ) * (charFun ρ q - (ρ.real Set.univ : ℂ) -
    (q : ℝ) * (at4 (meanCharge c r) i) * Complex.I)
  push_cast
  ring

private theorem finite_coherentProjected (c : Constants) {H : Hilbert} (S : Sectors H)
    (r : Amp) (i : Index) (s : ℝ) : IsFiniteMeasure (coherentProjected c S r i s) := by
  let _ := poissonLaw_probability c S r s
  exact Measure.isFiniteMeasure_map _ _

private theorem coherentProjected_memLp (c : Constants) {H : Hilbert} (S : Sectors H)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) (i : Index)
    (s : ℝ) (m : ℕ) : MemLp id m (coherentProjected c S r i s) := by
  let μ := poissonLaw c S r s
  let _ := poissonLaw_probability c S r s
  let _ := finite_coherentProjected c S r i s
  let F := S.fock c.hbar
  let a := s^2 * at4 (meanCharge c r) i
  let T (p : Four) : ℝ := s⁻¹ * (at4 p i - a)
  have hT : Continuous T := continuous_const.mul ((continuous_chargeCoord i).sub continuous_const)
  apply memLp_of_integrable_norm_pow continuous_id.aestronglyMeasurable
  apply (integrable_map_measure (f := T) ((continuous_norm.pow m).aestronglyMeasurable)
    hT.measurable.aemeasurable).mpr
  obtain ⟨v, _, hv⟩ := smooth_coherent_line c S hr he m
  let g (p : Four) : ℂ := ((1 + p.1) ^ m : ℝ)
  have hg : BorelWeight m g := by
    refine ⟨by unfold g; fun_prop, fun p hp => ?_⟩
    have hz := (norm_nonneg _).trans hp
    simp only [g, Complex.norm_real, Real.rpow_natCast]
    rw [Real.norm_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + p.1) m)]
  have hI := (charge_test F c.quantum (hv s) hg).1
  change Integrable g μ at hI
  have hReal : Integrable (fun p : Four => (1 + p.1)^m) μ := by
    simpa only [ContinuousLinearMap.comp_apply, g, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp hI
  have hCone : ∀ᵐ p ∂μ, p ∈ cone := by
    rw [ae_iff]
    exact (lawZero F.charge measurableCone.compl _).mpr (by
      rw [charge_future F c.quantum.le, zero_apply])
  let K := ‖s⁻¹‖ * (1 + ‖a‖)
  refine (hReal.const_mul (K^m)).mono' (hT.norm.pow m).aestronglyMeasurable ?_
  filter_upwards [hCone] with p hp
  have hp₀ : 0 ≤ p.1 := (norm_nonneg _).trans hp
  have hAt : ‖at4 p i‖ ≤ p.1 :=
    (norm_coord p i).trans (by rw [Prod.norm_def, Real.norm_of_nonneg hp₀]; exact max_le le_rfl hp)
  change ‖‖T p‖ ^ m‖ ≤ K^m * (1 + p.1)^m
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ m
  dsimp only [T]
  rw [norm_mul, show K = ‖s⁻¹‖ * (1 + ‖a‖) from rfl, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ p.1 + ‖a‖ := (norm_sub_le _ _).trans (add_le_add_left hAt _)
    _ ≤ (1 + ‖a‖) * (1 + p.1) := by nlinarith [mul_nonneg (norm_nonneg a) hp₀]

/-- Every centered coordinate of the ordinary coherent charge has all its
even moments bounded uniformly at count scales at least one. -/
theorem coherent_projected_charge_even_moment_bound (c : Constants) {H : Hilbert} (S : Sectors H)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) (i : Index) (k : ℕ) :
    ∃ B : ℝ, ∀ s, 1 ≤ s →
      (∫ p, (s⁻¹ * (at4 p i - s^2 * at4 (meanCharge c r) i)) ^ (2*k) ∂poissonLaw c S r s) ≤ B := by
  let _ := finite_jumpMeasure c hr i
  obtain ⟨B, hB⟩ := centered_compoundPoisson_even_moment_bound (jumpMeasure_memLp c hr he i)
    (coherentProjected c S r i) (finite_coherentProjected c S r i)
    (coherentProjected_memLp c S hr he i) (fun s t _ => coherentProjected_char c S hr he i s t) k
  refine ⟨B, fun s hs => ?_⟩
  have hm : Measurable (fun p : Four => s⁻¹ * (at4 p i - s^2 * at4 (meanCharge c r) i)) :=
    (continuous_const.mul ((continuous_chargeCoord i).sub continuous_const)).measurable
  have h := hB s hs
  rw [coherentProjected, integral_map hm.aemeasurable (f := fun p : ℝ => p ^ (2*k))
    ((continuous_id.pow (2*k)).aestronglyMeasurable)] at h
  exact h

private theorem norm_unit4 (i : Index) : ‖unit4 i‖ = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [unit4, Prod.norm_def]
  · simp [unit4, Prod.norm_def, axis, PiLp.norm_single]

private theorem radial_of_coord (p : Four) (m : ℕ) :
    (1 + ‖p‖)^m ≤ 5^m * (1 + ∑ i : Index, ‖at4 p i‖^m) := by
  obtain ⟨i, hi, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset Index)
    (fun j => ‖at4 p j‖) Finset.univ_nonempty
  have hnorm : ‖p‖ ≤ 4 * ‖at4 p i‖ := calc
    ‖p‖ = ‖∑ j, at4 p j • unit4 j‖ := by rw [QG.Scalar.Geometry.Gauge.unit_expansion]
    _ ≤ ∑ j, ‖at4 p j • unit4 j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Index, ‖at4 p i‖ := by
      simpa only [norm_smul, norm_unit4, mul_one] using Finset.sum_le_sum hMax
    _ = _ := by simp [Index]
  have hcap : 1 + ‖p‖ ≤ 5 * max 1 ‖at4 p i‖ := by
    have h₁ := le_max_left (1 : ℝ) ‖at4 p i‖
    have h₂ := le_max_right (1 : ℝ) ‖at4 p i‖
    linarith
  refine (pow_le_pow_left₀ (by positivity) hcap m).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases h : ‖at4 p i‖ ≤ 1
  · rw [max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  · rw [max_eq_right (le_of_not_ge h)]
    exact (Finset.single_le_sum (fun (_ : Index) _ => pow_nonneg (norm_nonneg _) _) hi).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The comoving coherent charge centered at its compound-Poisson drift
and divided by the count scale. -/
def coherentCentered (c : Constants) {H : Hilbert} (S : Sectors H)
    (r : Amp) (s : ℝ) : Measure Four :=
  (poissonLaw c S r s).map (fun p => s⁻¹ • (p - s^2 • meanCharge c r))

private theorem coherentCentered_project (c : Constants) {H : Hilbert} (S : Sectors H)
    (r : Amp) (s : ℝ) (i : Index) :
    (coherentCentered c S r s).map (fun p => at4 p i) = coherentProjected c S r i s := by
  rw [coherentCentered, coherentProjected, Measure.map_map (continuous_chargeCoord i).measurable (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp_apply, at4_smul, at4_sub]

private theorem coherentCentered_finite (c : Constants) {H : Hilbert} (S : Sectors H) (r : Amp) (s : ℝ) :
    IsProbabilityMeasure (coherentCentered c S r s) := by
  let _ := poissonLaw_probability c S r s
  unfold coherentCentered
  infer_instance

private theorem coherentCentered_radial (c : Constants) {H : Hilbert} (S : Sectors H)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, 1 ≤ s →
      Integrable (fun p : Four => (1 + ‖p‖)^(2*k)) (coherentCentered c S r s) ∧
      (∫ p : Four, (1 + ‖p‖)^(2*k) ∂coherentCentered c S r s) ≤ B := by
  have hcoord (i : Index) := coherent_projected_charge_even_moment_bound c S hr he i k
  choose K hK using hcoord
  refine ⟨max 0 (5^(2*k) * (1 + ∑ i, K i)), le_max_left _ _, fun s hs => ?_⟩
  let μ := coherentCentered c S r s
  let _ : IsProbabilityMeasure μ := coherentCentered_finite c S r s
  have hDim (i : Index) : Integrable (fun p : Four => ‖at4 p i‖^(2*k)) μ := by
    let _ := finite_coherentProjected c S r i s
    have h := (coherentProjected_memLp c S hr he i s (2*k)).integrable_norm_pow'
    rw [← coherentCentered_project c S r s i] at h
    exact h.comp_aemeasurable (continuous_chargeCoord i).measurable.aemeasurable
  have hBound (i : Index) : (∫ p, ‖at4 p i‖^(2*k) ∂μ) ≤ K i := by
    have heven (z : ℝ) : ‖z‖^(2*k) = z^(2*k) := by
      rw [pow_mul, pow_mul, Real.norm_eq_abs, sq_abs]
    have hm : Measurable (fun p : Four => s⁻¹ • (p - s^2 • meanCharge c r)) := by fun_prop
    have hf : Continuous (fun p : Four => at4 p i ^ (2*k)) := (continuous_chargeCoord i).pow _
    simp_rw [heven]
    unfold μ coherentCentered
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    simp only [at4_smul, at4_sub]
    exact hK i s hs
  have hmajor : Integrable (fun p : Four => 5^(2*k) *
      (1 + ∑ i : Index, ‖at4 p i‖^(2*k))) μ :=
    ((integrable_const _).add (integrable_finsetSum _ fun i _ => hDim i)).const_mul _
  have hI : Integrable (fun p : Four => (1 + ‖p‖)^(2*k)) μ :=
    hmajor.mono' (by fun_prop) (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (show 0 ≤ (1 + ‖p‖)^(2*k) by positivity)]
      exact radial_of_coord p _)
  refine ⟨hI, (integral_mono hI hmajor (fun p => radial_of_coord p _)).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const 1) (integrable_finsetSum _ fun i _ => hDim i),
    integral_finsetSum _ (fun i _ => hDim i), integral_const, probReal_univ, one_smul]
  have hsum : (∑ i : Index, ∫ p, ‖at4 p i‖^(2*k) ∂μ) ≤ ∑ i, K i :=
    Finset.sum_le_sum fun i _ => hBound i
  have h5 : (0 : ℝ) ≤ 5^(2*k) := by positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hsum 1) h5).trans (le_max_right _ _)

/-- Uniform centered radial graph bounds for the ordinary vacuum column
in the actual physical charge resolution and with the physical dilation,
strength and signed free duration. -/
theorem physicalOrdinaryReturn_centered_graph_bound {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (d : History)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) (k : ℕ) :
    ∃ B : ℝ, ∀ L b : ℝ, 0 < L → 1 ≤ L*b^2 →
      ∃ y, Graph (x.C.charge.mult fun p =>
        (((1 + ‖(b^2)⁻¹ • (p - (L*b^4) • meanCharge c r)‖)^k : ℝ) : ℂ))
        (physicalOrdinaryReturn x d r L b x.o) y ∧ ‖y‖ ≤ B := by
  obtain ⟨B, _, hB⟩ := coherentCentered_radial c S hr he k
  refine ⟨Real.sqrt B, fun L b hL hs => ?_⟩
  let v := physicalOrdinaryReturn x d r L b x.o
  let T (p : Four) : Four := (b^2)⁻¹ • (p - (L*b^4) • meanCharge c r)
  let f (p : Four) : ℂ := (((1 + ‖T p‖)^k : ℝ) : ℂ)
  have hT : Measurable T := by unfold T; fun_prop
  have hf : Measurable f :=
    Complex.continuous_ofReal.measurable.comp ((measurable_const.add hT.norm).pow_const _)
  have heq (p : Four) : ‖f p‖^2 = (1 + ‖T p‖)^(2*k) := by
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Nat.mul_comm 2 k, pow_mul]
  have hLaw : (x.C.charge.law v).map T = coherentCentered c S r (L*b^2) :=
    physicalOrdinaryReturn_centered_law S hF d r hL
  obtain ⟨hI, hBound⟩ := hB (L*b^2) hs
  rw [← hLaw] at hI hBound
  have hComp := hI.comp_aemeasurable hT.aemeasurable
  change Integrable (fun p => (1 + ‖T p‖)^(2*k)) (x.C.charge.law v) at hComp
  obtain ⟨y, hy⟩ := graphExists.mp ((x.C.charge.domain f hf v).mpr (by simpa only [heq] using hComp))
  refine ⟨y, hy, Real.le_sqrt_of_sq_le ?_⟩
  rw [graphNorm x.C.charge hf hy]
  simp_rw [heq]
  rw [integral_map hT.aemeasurable (f := fun p : Four => (1 + ‖p‖)^(2*k))
    (by fun_prop)] at hBound
  exact hBound

private def projectedDot (u : Four) : Four →L[ℝ] ℝ :=
  ∑ i : Index, at4 u i • QG.Scalar.Geometry.Gauge.coordinate i

private theorem projectedDot_apply (u p : Four) : projectedDot u p = dot4 u p := by
  simp only [projectedDot, sum_apply, smul_apply, QG.Scalar.Geometry.Gauge.coordinate_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [dot4, at4, Fin.cases_zero, Fin.cases_succ, PiLp.inner_apply, Real.inner_apply]

private def projectedJump (c : Constants) (r : Amp) (u : Four) : Measure ℝ :=
  (volume.withDensity fun k => ENNReal.ofReal (ScalarModel.sq r k)).map (fun k => projectedDot u (quantum c k))

private theorem projectedJump_measurable (c : Constants) (u : Four) :
    Measurable (fun k => projectedDot u (quantum c k)) := by
  refine (projectedDot u).continuous.measurable.comp ?_
  unfold quantum nullVec
  fun_prop

private theorem finite_projectedJump (c : Constants) {r : Amp} (hr : Amplitude r) (u : Four) :
    IsFiniteMeasure (projectedJump c r u) := by
  let _ : IsFiniteMeasure (volume.withDensity fun k => ENNReal.ofReal (ScalarModel.sq r k)) :=
    isFiniteMeasure_withDensity_ofReal (sqAmp_integrable hr).hasFiniteIntegral
  exact Measure.isFiniteMeasure_map _ _

private theorem projectedJump_integral (c : Constants) {r : Amp} (hr : Amplitude r)
    (u : Four) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) :
    (∫ z, f z ∂projectedJump c r u) = ∫ k, ScalarModel.sq r k • f (projectedDot u (quantum c k)) := by
  rw [projectedJump, integral_map (projectedJump_measurable c u).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      (sqAmp_integrable hr).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sqAmp_nonneg _ _)]

private theorem projectedJump_second (c : Constants) {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) (u : Four) : MemLp id 2 (projectedJump c r u) := by
  let _ := finite_projectedJump c hr u
  apply (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr
  apply (integrable_map_measure
    (show Continuous (fun z : ℝ => z^2) from continuous_id.pow 2).aestronglyMeasurable
    (projectedJump_measurable c u).aemeasurable).mpr
  refine (integrable_withDensity_iff_integrable_smul₀'
    (sqAmp_integrable hr).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr ?_
  have heq (k : Space3) :
      ScalarModel.sq r k * projectedDot u (quantum c k)^2 =
        ∑ i : Index, ∑ j : Index, (at4 u i * at4 u j) *
          (at4 (quantum c k) i * at4 (quantum c k) j * ScalarModel.sq r k) := by
    simp only [projectedDot, sum_apply, smul_apply, smul_eq_mul,
      QG.Scalar.Geometry.Gauge.coordinate_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change Integrable (fun k => (ENNReal.ofReal (ScalarModel.sq r k)).toReal *
    projectedDot u (quantum c k)^2) volume
  simp only [ENNReal.toReal_ofReal (sqAmp_nonneg _ _), heq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (charge_second_moment c hr he i j).const_mul _

private theorem coherentCentered_char_as_poisson (c : Constants) {H : Hilbert} (S : Sectors H)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) (u : Four) (s : ℝ) :
    characteristic (coherentCentered c S r s) u =
       Complex.exp (centeredPoissonExponent (projectedJump c r u) s 1) := by
  let ρ := projectedJump c r u
  let _ := finite_projectedJump c hr u
  let a := dot4 u (meanCharge c r)
  let t := s⁻¹
  have hd (p : Four) : dot4 u (s⁻¹ • (p - s^2 • meanCharge c r)) = t * (dot4 u p - s^2*a) := by
    simp only [← projectedDot_apply, map_smul, map_sub, t, a, smul_eq_mul]
  have hcoord (p : Four) : dot4 (t • u) p = t * dot4 u p := by
    simp only [dot4, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
    ring
  have hfun (p : Four) : cis (dot4 u (s⁻¹ • (p - s^2 • meanCharge c r))) =
      cis (dot4 (t • u) p) * cis (-(t * (s^2*a))) := by
    rw [hd, hcoord, cis, cis, cis, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [coherentCentered, characteristic, integral_map (by fun_prop : Measurable (fun p : Four =>
    s⁻¹ • (p - s^2 • meanCharge c r))).aemeasurable
    (show Continuous (fun p => cis (dot4 u p)) by
      simp_rw [← projectedDot_apply]
      unfold cis
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (projectedDot u).continuous))).aestronglyMeasurable]
  simp_rw [hfun, integral_mul_const]
  change characteristic (poissonLaw c S r s) (t • u) * cis (-(t * (s^2*a))) = _
  rw [poissonLaw_characteristic c S hr, cis, ← Complex.exp_add]
  simp_rw [hcoord]
  have hρchar : charFun ρ t - (ρ.real Set.univ : ℂ) =
      ∫ k, (cis (t * dot4 u (quantum c k)) - 1) * ScalarModel.sq r k := by
    have hM : (ρ.real Set.univ : ℂ) = ∫ z : ℝ, (1 : ℂ) ∂ρ := by simp
    rw [hM, charFun_apply_real, ← integral_sub]
    · rw [projectedJump_integral c hr u (show Continuous (fun z : ℝ =>
          Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) - 1) by fun_prop)]
      apply integral_congr_ae
      exact ae_of_all _ fun k => by simp [cis, projectedDot_apply, mul_comm, Complex.real_smul]
    · exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    · exact integrable_const _
  have ha : (∫ z : ℝ, z ∂ρ) = a := by
    rw [projectedJump_integral c hr u (f := fun z : ℝ => z) continuous_id, show a = dot4 u (meanCharge c r) from rfl,
      ← projectedDot_apply, meanCharge, ← (projectedDot u).integral_comp_comm
        (meanCharge_integrable c hr he)]
    exact integral_congr_ae (ae_of_all _ fun k => (map_smul (projectedDot u) _ _).symm)
  rw [← hρchar, centeredPoissonExponent, ha]
  congr 1
  rw [mul_one, ← show t = s⁻¹ from rfl]
  push_cast
  ring

/-- Pointwise Gaussian characteristic limit for the centered ordinary vacuum
comparison, with the return-wave covariance and the physical count scale. -/
theorem coherentCentered_characteristic_tendsto (c : Constants) {H : Hilbert} (S : Sectors H)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) (u : Four) :
    Tendsto (fun s : ℝ => characteristic (coherentCentered c S r s) u) atTop
      (𝓝 (Real.exp (-quadCharge c r u / 2) : ℂ)) := by
  let _ := finite_projectedJump c hr u
  have hQ : (∫ p : ℝ, p^2 ∂projectedJump c r u) = quadCharge c r u := by
    rw [projectedJump_integral c hr u (f := fun z : ℝ => z^2) (continuous_id.pow 2), quadCharge]
    exact integral_congr_ae (ae_of_all _ fun k => by simp only [smul_eq_mul, projectedDot_apply, mul_comm])
  have h := centeredPoissonExponent_tendsto (projectedJump_second c hr he u)
  rw [hQ] at h
  have hx := (Complex.continuous_exp.tendsto _).comp h
  have heq : Complex.exp (-((quadCharge c r u : ℝ) : ℂ) / 2) =
      (Real.exp (-quadCharge c r u / 2) : ℂ) := by rw [Complex.ofReal_exp]; push_cast; rfl
  rw [heq] at hx
  exact hx.congr fun s => (coherentCentered_char_as_poisson c S hr he u s).symm

private abbrev FourHilbert := WithLp 2 Four

private theorem characteristic_hilbert (μ : Measure Four) (u : FourHilbert) :
    charFun (μ.map (WithLp.toLp 2)) u = characteristic μ (WithLp.ofLp u) := by
  have hm : Continuous (WithLp.toLp 2 : Four → FourHilbert) := WithLp.prod_continuous_toLp 2 _ _
  rw [charFun_apply, characteristic, integral_map hm.measurable.aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [cis, dot4, WithLp.prod_inner_apply, Real.inner_apply]
    congr 1
    rw [mul_comm Complex.I, mul_comm (WithLp.ofLp u).1 p.1, real_inner_comm]
  · exact (show Continuous (fun x : FourHilbert => Complex.exp (⟪x, u⟫_ℝ * Complex.I)) by
      fun_prop).aestronglyMeasurable

private theorem coherentCentered_test_tendsto (c : Constants) {H : Hilbert} (S : Sectors H)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {ν : Measure Four} [IsProbabilityMeasure ν]
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) :
    ∀ f : Four → ℝ, Continuous f → (∃ B, ∀ p, |f p| ≤ B) →
      Tendsto (fun n => ∫ p, f p ∂coherentCentered c S r (s n)) atTop (𝓝 (∫ p, f p ∂ν)) := by
  have hTo : Continuous (WithLp.toLp 2 : Four → FourHilbert) := WithLp.prod_continuous_toLp 2 _ _
  have hFrom : Continuous (WithLp.ofLp : FourHilbert → Four) := WithLp.prod_continuous_ofLp 2 _ _
  let p (n : ℕ) : ProbabilityMeasure FourHilbert :=
    ⟨(coherentCentered c S r (s n)).map (WithLp.toLp 2),
      (Measure.isProbabilityMeasure_map_iff hTo.measurable.aemeasurable).mpr
        (coherentCentered_finite c S r (s n))⟩
  let q : ProbabilityMeasure FourHilbert := ⟨ν.map (WithLp.toLp 2), inferInstance⟩
  have hh : Tendsto p atTop (𝓝 q) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro u
    change Tendsto (fun n =>
      charFun ((coherentCentered c S r (s n)).map (WithLp.toLp 2)) u) atTop
      (𝓝 (charFun (ν.map (WithLp.toLp 2)) u))
    simp_rw [characteristic_hilbert, hν]
    exact (coherentCentered_characteristic_tendsto c S hr he (WithLp.ofLp u)).comp hs
  intro f hf ⟨M, hM⟩
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (f ∘ WithLp.ofLp) (hf.comp hFrom) M
    (fun u => by simpa only [Function.comp_apply, Real.norm_eq_abs] using hM (WithLp.ofLp u))
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hh g
  have eq (μ : Measure Four) : (∫ u, g u ∂μ.map (WithLp.toLp 2)) = ∫ z, f z ∂μ := by
    rw [integral_map hTo.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  change Tendsto (fun n => ∫ u, g u ∂(coherentCentered c S r (s n)).map (WithLp.toLp 2)) atTop
    (𝓝 (∫ u, g u ∂ν.map (WithLp.toLp 2))) at hG
  simpa only [eq] using hG

private theorem integral_tendsto_of_uniform_square {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] {μ : ℕ → Measure X} {ν : Measure X}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) [IsProbabilityMeasure ν]
    (hweak : ∀ g : X → ℝ, Continuous g → (∃ B, ∀ p, |g p| ≤ B) →
      Tendsto (fun n => ∫ p, g p ∂μ n) atTop (𝓝 (∫ p, g p ∂ν)))
    {f : X → ℝ} (hf : Continuous f) (hI : Integrable (fun p => (f p)^2) ν)
    {B : ℝ} (hB : ∀ᶠ n in atTop, Integrable (fun p => (f p)^2) (μ n) ∧
      (∫ p, (f p)^2 ∂μ n) ≤ B) :
    Integrable f ν ∧ (∀ᶠ n in atTop, Integrable f (μ n)) ∧
      Tendsto (fun n => ∫ p, f p ∂μ n) atTop (𝓝 (∫ p, f p ∂ν)) := by
  have hF (ρ : Measure X) [IsProbabilityMeasure ρ] (hSq : Integrable (fun p => (f p)^2) ρ) :
      Integrable f ρ := ((integrable_const 1).add hSq).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun p => by
      change |f p| ≤ 1 + (f p)^2
      nlinarith [sq_nonneg (|f p| - 1), sq_abs (f p)])
  refine ⟨hF ν hI, hB.mono (fun n hn => by let _ := hμ n; exact hF (μ n) hn.1), ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let Bν := ∫ p, (f p)^2 ∂ν
  let M := 4 * (|B| + |Bν| + 1) / ε
  have hM : 0 < M := by unfold M; positivity
  let g (p : X) := f p / (1 + |f p| / M)
  have hden (p : X) : 0 < 1 + |f p| / M := by positivity
  have hg : Continuous g :=
    hf.div (continuous_const.add (hf.abs.div_const _)) (fun p => (hden p).ne')
  have hgB (p : X) : |g p| ≤ M := by
    dsimp only [g]
    rw [abs_div, abs_of_pos (hden p), div_le_iff₀ (hden p)]
    have h : M * (1 + |f p| / M) = M + |f p| := by field_simp
    rw [h]
    linarith
  have hgap (p : X) : |f p - g p| ≤ (f p)^2 / M := by
    have he : f p - g p = (f p * (|f p| / M)) / (1 + |f p| / M) := by
      dsimp only [g]
      field_simp [(hden p).ne']
      ring
    rw [he, abs_div, abs_mul, abs_div, abs_abs, abs_of_pos hM, abs_of_pos (hden p),
      ← mul_div_assoc, ← pow_two, sq_abs]
    apply div_le_self (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  have hE (ρ : Measure X) [IsProbabilityMeasure ρ] (hSq : Integrable (fun p => (f p)^2) ρ) :
      |(∫ p, f p ∂ρ) - (∫ p, g p ∂ρ)| ≤ (∫ p, (f p)^2 ∂ρ) / M := by
    have hG : Integrable g ρ := Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgB p)
    rw [← integral_sub (hF ρ hSq) hG, ← integral_div, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hSq.div_const M) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hgap p)
  have hBn : B / M < ε / 4 := by
    rw [div_lt_iff₀ hM]
    have he : ε / 4 * M = |B| + |Bν| + 1 := by unfold M; field_simp
    rw [he]
    linarith [le_abs_self B, abs_nonneg Bν]
  have hBν : Bν / M < ε / 4 := by
    rw [div_lt_iff₀ hM]
    have he : ε / 4 * M = |B| + |Bν| + 1 := by unfold M; field_simp
    rw [he]
    linarith [le_abs_self Bν, abs_nonneg B]
  filter_upwards [hB, Metric.tendsto_nhds.mp (hweak g hg ⟨M, hgB⟩) (ε/2) (by positivity)] with n hn hd
  let _ := hμ n
  have h₁ := (hE (μ n) hn.1).trans_lt ((div_le_div_of_nonneg_right hn.2 hM.le).trans_lt hBn)
  have h₂ := (hE ν hI).trans_lt hBν
  rw [Real.dist_eq] at hd ⊢
  have htri := abs_add_le ((∫ p, f p ∂μ n) - (∫ p, g p ∂μ n))
    (((∫ p, g p ∂μ n) - (∫ p, g p ∂ν)) + ((∫ p, g p ∂ν) - (∫ p, f p ∂ν)))
  rw [show ((∫ p, f p ∂μ n) - (∫ p, g p ∂μ n)) +
      (((∫ p, g p ∂μ n) - (∫ p, g p ∂ν)) + ((∫ p, g p ∂ν) - (∫ p, f p ∂ν))) =
      (∫ p, f p ∂μ n) - (∫ p, f p ∂ν) by ring] at htri
  have htri' := abs_add_le ((∫ p, g p ∂μ n) - (∫ p, g p ∂ν))
    ((∫ p, g p ∂ν) - (∫ p, f p ∂ν))
  rw [abs_sub_comm (∫ p, g p ∂ν) (∫ p, f p ∂ν)] at htri'
  linarith only [htri, htri', h₁, h₂, hd]

private theorem monomial_square_le_radial (a : Index → ℕ) (p : Four) :
    chargeMonomial a p ^ 2 ≤ (1 + ‖p‖)^(2 * ∑ i, a i) := by
  have hb : ‖chargeMonomial a p‖ ≤ (1 + ‖p‖)^(∑ i, a i) := by
    rw [chargeMonomial, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((norm_coord p i).trans (by linarith)) _
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simpa only [Real.norm_eq_abs, sq_abs, ← pow_mul, Nat.mul_comm 2 (∑ i, a i)] using hs

private theorem gaussian_radial_integrable (c : Constants) (r : Amp) {ν : Measure Four}
    [IsProbabilityMeasure ν]
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) (m : ℕ) :
    Integrable (fun p : Four => (1 + ‖p‖)^m) ν := by
  have hDim (i : Index) : Integrable (fun p => ‖at4 p i‖^m) ν := by
    have hh := charge_projected_gaussian c r hν (unit4 i)
    have hEq : (fun p : Four => at4 p i) = dot4 (unit4 i) := by
      funext p
      simpa only [one_smul, one_mul] using (dot4_coord i 1 p).symm
    have hm : MemLp id m (ν.map (fun p => at4 p i)) := by
      rw [(congrArg (fun f => ν.map f) hEq).trans hh]
      exact memLp_id_gaussianReal' _ (by simp)
    exact hm.integrable_norm_pow'.comp_aemeasurable (continuous_chargeCoord i).measurable.aemeasurable
  have hmajor : Integrable (fun p : Four => 5^m * (1 + ∑ i : Index, ‖at4 p i‖^m)) ν :=
    ((integrable_const _).add (integrable_finsetSum _ fun i _ => hDim i)).const_mul _
  exact hmajor.mono' (by fun_prop) (ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (show 0 ≤ (1 + ‖p‖)^m by positivity)]
    exact radial_of_coord p _)

/-- Centered mixed moments of the physical ordinary comparison column
converge to the return-wave Gaussian when `L*b²` tends to infinity. -/
theorem physicalOrdinaryReturn_moments {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (d : History)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hs : Tendsto (countScale L b) atTop atTop)
    {ν : Measure Four} [IsProbabilityMeasure ν]
    (hν : ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) :
    ChargeMomentConvergence (fun n => (x.C.charge.law
      (physicalOrdinaryReturn x d r (L n) (b n) x.o)).map
        (fun p => (b n ^ 2)⁻¹ • (p - (L n * b n ^ 4) • meanCharge c r))) ν := by
  have hEq : ∀ᶠ n in atTop,
      (x.C.charge.law (physicalOrdinaryReturn x d r (L n) (b n) x.o)).map
        (fun p => (b n ^ 2)⁻¹ • (p - (L n * b n ^ 4) • meanCharge c r)) =
      coherentCentered c S r (countScale L b n) := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    exact physicalOrdinaryReturn_centered_law S hF d r hn
  intro a
  let f := chargeMonomial a
  let k := ∑ i : Index, a i
  have hf : Continuous f := by
    apply continuous_finsetProd
    intro i _
    exact (continuous_chargeCoord i).pow _
  have hνSq : Integrable (fun p => (f p)^2) ν :=
    (gaussian_radial_integrable c r hν (2*k)).mono' (hf.pow _).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact monomial_square_le_radial a p)
  obtain ⟨B, _, hrad⟩ := coherentCentered_radial c S hr he k
  have hB : ∀ᶠ n in atTop,
      Integrable (fun p => (f p)^2) (coherentCentered c S r (countScale L b n)) ∧
      (∫ p, (f p)^2 ∂coherentCentered c S r (countScale L b n)) ≤ B := by
    filter_upwards [hs.eventually (eventually_ge_atTop 1)] with n hn
    obtain ⟨hI, hle⟩ := hrad _ hn
    have hm : Integrable (fun p => (f p)^2) (coherentCentered c S r (countScale L b n)) :=
      hI.mono' (hf.pow _).aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact monomial_square_le_radial a p)
    exact ⟨hm, (integral_mono hm hI (monomial_square_le_radial a)).trans hle⟩
  obtain ⟨hI, hEventually, hT⟩ := integral_tendsto_of_uniform_square
    (fun n => coherentCentered_finite c S r (countScale L b n))
    (coherentCentered_test_tendsto c S hr he hs hν) hf hνSq hB
  refine ⟨hI, ?_, ?_⟩
  · filter_upwards [hEq, hEventually] with n hn h
    rw [hn]
    exact h
  · apply hT.congr'
    filter_upwards [hEq] with n hn
    rw [hn]
    rfl

/-- At a finite count scale, the scaled physical ordinary comparison
converges in every polynomially weighted total variation norm. The
unscaled physical energy has the same atom at zero as the scaled charge. -/
theorem physicalOrdinaryReturn_finite_counts {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (d : History)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {s : ℝ} (hs : Tendsto (countScale L b) atTop (𝓝 s)) :
    let μ := fun n => x.C.charge.law (physicalOrdinaryReturn x d r (L n) (b n) x.o)
    WeightedTV (fun n => (μ n).map fun p => L n • p) (poissonLaw c S r s) ∧
      Tendsto (fun n => (μ n).real {p | p.1 = 0}) atTop
        (𝓝 (Real.exp (-s ^ 2 * normAmp r ^ 2))) := by
  let f (a : ℝ) := S.displacement (a • r) S.vac
  have hf : SmoothFamily (S.fock c.hbar).energy f := smooth_coherent_line c S hr he
  have hdom (j : ℝ) : f s ∈ ((S.fock c.hbar).energy.power j).domain := by
    obtain ⟨k, hk⟩ := exists_nat_ge j
    obtain ⟨_, _, hg⟩ := hf k
    exact powerDomainAnti (freeOrbit _ c.quantum).positive hk (hg s).choose
  have ht : WeightedTV (fun n => poissonLaw c S r (countScale L b n)) (poissonLaw c S r s) :=
    charge_tv (S.fock c.hbar) c.quantum (fun n => f (countScale L b n)) (f s)
      (.of_forall fun n => by dsimp [f]; rw [LinearIsometryEquiv.norm_map, S.vac_norm])
      (fun j _ => hdom j) (fun j _ => (smooth_tracks hf hs).real_order (freeOrbit _ c.quantum).positive j)
  dsimp only
  refine ⟨?_, ?_⟩
  · intro j hj ε hε
    filter_upwards [hL.eventually (eventually_gt_atTop 0), ht j hj ε hε] with n hn h
    rw [physicalOrdinaryReturn_law S hF d r hn, Measure.map_map (by fun_prop) (by fun_prop)]
    have hi : (fun p : Four => L n • p) ∘ (fun p : Four => (L n)⁻¹ • p) = id := by
      funext p
      simp [Function.comp_apply, smul_smul, hn.ne']
    rw [hi, Measure.map_id]
    exact h
  · have hm : MeasurableSet {p : Four | p.1 = 0} := measurable_fst (measurableSet_singleton _)
    rw [← poissonLaw_zero_energy c S hr s]
    apply (tv_event ht hm).congr'
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    rw [physicalOrdinaryReturn_law S hF d r hn]
    simp only [measureReal_def, Measure.map_apply (by fun_prop : Measurable (fun p : Four => (L n)⁻¹ • p)) hm]
    have hi : (fun p : Four => (L n)⁻¹ • p) ⁻¹' {p : Four | p.1 = 0} = {p : Four | p.1 = 0} := by
      ext p
      simp [hn.ne']
    rw [hi, countScale]

/-- Transfer the ordinary comparison's Gaussian and mixed-moment limit
when an exact exit has the requisite centered graphs and is close in norm
up to phase. The fixed-incident large-charge estimate remains a premise. -/
theorem many_of_physicalOrdinaryReturn_compare {c : Constants} {x : Realized c}
    (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (d : History)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hs : Tendsto (countScale L b) atTop atTop)
    (hc : ∀ v ∈ (x.F.energy.power (5/3)).domain, LargeCharge w d r L b v)
    (γ : ℕ → ℝ)
    (hclose : Tendsto (fun n => ‖exitRun w d (L n) (b n) x.o -
      cis (γ n) • physicalOrdinaryReturn x d r (L n) (b n) x.o‖) atTop (𝓝 0))
    (hrad : ∀ k : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop, ∃ y,
      Graph (x.C.charge.mult fun p =>
        (((1 + ‖(b n ^ 2)⁻¹ • (p - (L n * b n ^ 4) • meanCharge c r)‖) ^ k : ℝ) : ℂ))
        (exitRun w d (L n) (b n) x.o) y ∧ ‖y‖ ≤ B) : Many w d r L b := by
  refine many_of_norm_compare w d hr he hL hc (fun n => (L n * b n ^ 4) • meanCharge c r)
    (fun n => cis (γ n) • physicalOrdinaryReturn x d r (L n) (b n) x.o) hclose hrad ?_
  intro ν hν hG
  let _ := hν
  simpa only [phase_invariant] using physicalOrdinaryReturn_moments S hF d hr he hL hs hG

end QG.Scalar.Fields
