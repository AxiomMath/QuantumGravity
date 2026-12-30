import QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram
import QG.Scalar.Measurements.Area.Modular.AreaFlux

/-! Normalized scalar dipole amplitudes on the full three-dimensional momentum space. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate ENNReal SchwartzMap

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

private def dipoleDirection (H : Harmonics) (i : Fin 3) (k : Space3) : ℝ :=
  H.atMode (scalarDipoleMode i) (‖k‖⁻¹ • k)

private theorem dipoleDirection_measurable (H : Harmonics) (i : Fin 3) :
    Measurable (dipoleDirection H i) := by
  have h : Continuous (H.atMode (scalarDipoleMode i)) := (H.smooth 1 i 0).continuous
  exact h.measurable.comp (measurable_norm.inv.smul measurable_id)

private theorem dipoleDirection_polar (H : Harmonics) (i : Fin 3)
    (n : Angle) {r : ℝ} (hr : 0 < r) :
    dipoleDirection H i (r • n.val) = H.atMode (scalarDipoleMode i) n.val := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  unfold dipoleDirection
  rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem dipoleAngular_orthonormal (H : Harmonics) (i j : Fin 3) :
    (∫ n : Angle, H.atMode (scalarDipoleMode i) n.val *
      H.atMode (scalarDipoleMode j) n.val ∂solid) = if i = j then 1 else 0 := by
  have h := H.orthogonal 1 1 i j
  simpa only [Harmonics.atMode, scalarDipoleMode, eq_self, true_and, Fin.val_inj] using h

private def dipoleRadial (c : Constants) (I : Band) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (4 : ℂ) * (Complex.I * cis (r * (2 * I.center))) * f (2*r) / Real.sqrt (2*c.hbar*r)

private theorem dipoleRadial_measurable (c : Constants) (I : Band) {f : ℝ → ℂ}
    (hf : Measurable f) : Measurable (dipoleRadial c I f) := by
  unfold dipoleRadial cis
  fun_prop

private def dipoleLift (H : Harmonics) (i : Fin 3) (R : ℝ → ℂ) : Amp :=
  fun k => Sum.elim (fun _ => 0) (fun _ => (dipoleDirection H i k : ℂ) * R ‖k‖)

/-- The zero-extended scalar wave reconstructed from the real dipole profile. -/
def scalarDipoleAmplitude (c : Constants) (H : Harmonics) (I : Band) (i : Fin 3)
    (g : ℝ → ℝ) : Amp :=
  dipoleLift H i (dipoleRadial c I (transform1 (dipoleLine g)))

/-- The physical scalar component at the original Cauchy mark. -/
theorem scalarDipoleAmplitude_scalar (c : Constants) (H : Harmonics) (I : Band) (i : Fin 3)
    (g : ℝ → ℝ) (k : Space3) :
    scalarDipoleAmplitude c H I i g k sc =
      (4 : ℂ) * Complex.I * (H.atMode (scalarDipoleMode i) (‖k‖⁻¹ • k) : ℂ) *
        cis (‖k‖ * (2*I.center)) * transform1 (dipoleLine g) (2*‖k‖) /
          Real.sqrt (2*c.hbar*‖k‖) := by
  unfold scalarDipoleAmplitude dipoleLift sc dipoleDirection dipoleRadial
  dsimp only [Sum.elim_inr]
  ring

/-- All tensor components of the scalar dipole amplitude vanish. -/
theorem scalarDipoleAmplitude_tensor (c : Constants) (H : Harmonics) (I : Band) (i : Fin 3)
    (g : ℝ → ℝ) (k : Space3) (a b : Axis) : scalarDipoleAmplitude c H I i g k (tt a b) = 0 := rfl


private theorem dipoleLift_scalar (H : Harmonics) (i : Fin 3) (R : ℝ → ℂ) (k : Space3) :
    dipoleLift H i R k sc = (dipoleDirection H i k : ℂ) * R ‖k‖ := rfl

private theorem dipoleLift_tensor (H : Harmonics) (i : Fin 3) (R : ℝ → ℂ)
    (k : Space3) (a b : Axis) : dipoleLift H i R k (tt a b) = 0 := rfl

private theorem dipoleLift_polar (H : Harmonics) (i : Fin 3) (R : ℝ → ℂ)
    (n : Angle) {r : ℝ} (hr : 0 < r) :
    dipoleLift H i R (r • n.val) sc = (H.atMode (scalarDipoleMode i) n.val : ℂ) * R r := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  rw [dipoleLift_scalar, dipoleDirection_polar H i n hr,
    norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le]

private theorem dipoleLift_measurable (H : Harmonics) (i : Fin 3) {R : ℝ → ℂ}
    (hR : Measurable R) : Measurable (fun k => dipoleLift H i R k sc) :=
  (Complex.continuous_ofReal.measurable.comp (dipoleDirection_measurable H i)).mul
    (hR.comp measurable_norm)

private theorem radialWeighted_integrable {R : ℝ → ℝ}
    (hR : IntegrableOn (fun r : ℝ => r^2 * R r) (Ioi 0)) :
    Integrable (fun r : Ioi (0 : ℝ) => R r.val) (Measure.volumeIoiPow 2) := by
  have hp : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val^2)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const 2)
  unfold Measure.volumeIoiPow
  apply (integrable_withDensity_iff_integrable_smul' hp (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  have hi := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hR
  change Integrable (fun r : Ioi (0 : ℝ) => r.val^2 * R r.val) _ at hi
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] using hi

set_option maxHeartbeats 500000 in
private theorem dipoleLift_amplitude (H : Harmonics) (i : Fin 3) {R : ℝ → ℂ}
    (hm : Measurable R) (hR : IntegrableOn (fun r : ℝ => r^2 * ‖R r‖^2) (Ioi 0)) :
    Amplitude (dipoleLift H i R) := by
  constructor
  · intro a
    rcases a with ⟨u,v⟩ | a
    · change MemLp (fun _ : Space3 => (0 : ℂ)) 2 volume
      exact MemLp.zero
    cases a
    apply (memLp_two_iff_integrable_sq_norm (dipoleLift_measurable H i hm).aestronglyMeasurable).2
    let V : Space3 → ℝ := fun k => ‖dipoleLift H i R k sc‖^2
    change Integrable V
    suffices hi : IntegrableOn V ({(0 : Space3)}ᶜ) volume by
      simpa only [IntegrableOn, restrict_compl_singleton] using hi
    let e := (homeomorphUnitSphereProd Space3).toMeasurableEquiv
    have he := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
    have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
    rw [hd] at he
    apply (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).2
    apply ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding
      (g := V ∘ Subtype.val)).1
    have ha : Continuous (fun n : Angle => (H.atMode (scalarDipoleMode i) n.val)^2) :=
      (((H.smooth 1 i 0).continuous : Continuous (H.atMode (scalarDipoleMode i))).comp
        continuous_subtype_val).pow 2
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    have hA := ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := solid)
    have hP := hA.mul_prod (radialWeighted_integrable hR)
    exact hP.congr (ae_of_all _ fun p => by
      change (H.atMode (scalarDipoleMode i) p.1.val)^2 * ‖R p.2.val‖^2 =
        V (p.2.val • p.1.val)
      have hp : 0 < p.2.val := p.2.property
      change _ = ‖dipoleLift H i R (p.2.val • p.1.val) sc‖^2
      rw [dipoleLift_polar H i R p.1 hp, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs])
  · exact ae_of_all _ fun k => by
      simp only [Screen, dipoleLift_tensor, Finset.sum_const_zero, mul_zero, and_true, implies_true]

private theorem dipoleRadial_normSq (c : Constants) (I : Band) (f : ℝ → ℂ)
    {r : ℝ} (hr : 0 < r) : r^2 * ‖dipoleRadial c I f r‖^2 =
      (4/c.hbar) * ((2*r) * ‖f (2*r)‖^2) := by
  have hc := c.quantum
  have hp : 0 < 2*c.hbar*r := by positivity
  simp only [dipoleRadial, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    cis, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
    Real.sq_sqrt hp.le]
  field_simp [hc.ne', hr.ne']
  ring

private theorem dipoleRadial_weight (c : Constants) (I : Band) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r : ℝ => r * ‖f r‖^2) (Ioi 0)) :
    IntegrableOn (fun r : ℝ => r^2 * ‖dipoleRadial c I f r‖^2) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun r : ℝ => r * ‖f r‖^2) 0
    (by norm_num : (0 : ℝ) < 2)).2 (by simpa using hf)
  refine (h.const_mul (4/c.hbar)).congr ?_
  apply (ae_restrict_iff' measurableSet_Ioi).2
  exact ae_of_all _ fun r hr => (dipoleRadial_normSq c I f hr).symm

private theorem transform1_of_integrable_continuous {g : ℝ → ℝ} (hg : Integrable g) :
    Continuous (transform1 g) := by
  change Continuous (fun ξ => transform1 g ξ)
  simp_rw [transform1_of_integrable hg]
  apply Continuous.div_const
  apply continuous_of_dominated (bound := fun r => ‖g r‖)
  · intro ξ
    have hc : Continuous (fun r => cis (-ξ*r)) := by unfold cis; fun_prop
    exact hc.aestronglyMeasurable.mul (Complex.ofRealCLM.integrable_comp hg).aestronglyMeasurable
  · intro ξ
    exact ae_of_all _ fun r => by
      simp only [cis, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, le_rfl]
  · exact hg.norm
  · exact ae_of_all _ fun r => by unfold cis; fun_prop

/-- Ordinary amplitude admissibility for the reconstructed dipole, with the
Lebesgue momentum norm and the transverse-traceless screen condition. -/
theorem scalarDipoleAmplitude_admissible (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    Amplitude (scalarDipoleAmplitude c H I i g) := by
  have hi := dipoleLine_integrable hg.continuous (hg.continuous.integrable_of_hasCompactSupport hs)
  exact dipoleLift_amplitude H i
    (dipoleRadial_measurable c I (transform1_of_integrable_continuous hi).measurable)
    (dipoleRadial_weight c I (dipoleLine_weighted_integrable hg hs))

private theorem dipolePolar_complex {f : Space3 → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * ∫ n : Angle, f (r • n.val) ∂solid := by
  have hm := MeasurePreserving.symm (homeomorphUnitSphereProd Space3).toMeasurableEquiv
    (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  rw [hd] at hm
  let F := fun z : Angle × Ioi (0 : ℝ) => f (z.2.val • z.1.val)
  have hi : Integrable F (solid.prod (Measure.volumeIoiPow 2)) := by
    have hsub := (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : Space3)).compl).mp hf.integrableOn
    exact (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (g := f ∘ Subtype.val)).mpr hsub
  have he : (∫ z, F z ∂solid.prod (Measure.volumeIoiPow 2)) = ∫ x, f x := by
    have eq := hm.integral_comp' (fun x => f x.val)
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton] at eq
    exact eq
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  rw [← he, integral_prod_symm _ hi]
  unfold F
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 2) • ∫ n : Angle, f (r • n.val) ∂solid)]
  simp [NNReal.smul_def, max_eq_left (sq_nonneg _), Complex.real_smul]

private theorem dipoleLift_pair (H : Harmonics) (i j : Fin 3) (R S : ℝ → ℂ)
    (hR : Amplitude (dipoleLift H i R)) (hS : Amplitude (dipoleLift H j S)) :
    pairAmp (dipoleLift H i R) (dipoleLift H j S) =
      (if i = j then 1 else 0) * ∫ r in Ioi (0 : ℝ), (r : ℂ)^2 * (conj (R r) * S r) := by
  let F := dipoleLift H i R
  let G := dipoleLift H j S
  have hi : Integrable (fun k => conj (F k sc) * G k sc) :=
    ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hR.1 sc)).integrable_mul (hS.1 sc))
  have hp : pairAmp F G = ∫ k, conj (F k sc) * G k sc := by
    unfold pairAmp
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      apply Finset.sum_eq_single_of_mem sc (Finset.mem_univ sc)
      intro a _ ha
      rcases a with ⟨u,v⟩ | a
      · change conj (F k (tt u v)) * G k (tt u v) = 0
        simp only [F, dipoleLift_tensor, map_zero, zero_mul]
      · exact False.elim (ha (by cases a; rfl))
  change pairAmp F G = _
  rw [hp, dipolePolar_complex hi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have Hinner : (∫ n : Angle, conj (F (r • n.val) sc) * G (r • n.val) sc ∂solid) =
      (if i = j then 1 else 0) * (conj (R r) * S r) := by
    let X (n : Angle) := H.atMode (scalarDipoleMode i) n.val
    let Y (n : Angle) := H.atMode (scalarDipoleMode j) n.val
    calc
      _ = ∫ n : Angle, ((X n * Y n : ℝ) : ℂ) * (conj (R r) * S r) ∂solid := by
        apply integral_congr_ae
        exact ae_of_all _ fun n => by
          dsimp only [F, G, X, Y]
          rw [dipoleLift_polar H i R n hr, dipoleLift_polar H j S n hr]
          simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
      _ = _ := by
        rw [integral_mul_const]
        have hh : Integrable (fun n : Angle => X n * Y n) solid := by
          let : IsFiniteMeasure solid := by unfold solid; infer_instance
          have hX : Continuous X := (H.smooth 1 i 0).continuous.comp continuous_subtype_val
          have hY : Continuous Y := (H.smooth 1 j 0).continuous.comp continuous_subtype_val
          exact (hX.mul hY).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have he := Complex.ofRealCLM.integral_comp_comm hh
        change (∫ n, ((X n * Y n : ℝ) : ℂ) ∂solid) =
          ((∫ n, X n * Y n ∂solid : ℝ) : ℂ) at he
        rw [he, show (∫ n, X n * Y n ∂solid) = _ from dipoleAngular_orthonormal H i j]
        split_ifs <;> norm_num
  dsimp only
  rw [Hinner]
  ring

private theorem dipoleRadial_pair (c : Constants) (I : Band) (f g : ℝ → ℂ)
    {r : ℝ} (hr : 0 < r) : (r : ℂ)^2 * (conj (dipoleRadial c I f r) * dipoleRadial c I g r) =
      (4 / (c.hbar : ℂ)) * ((2*r : ℝ) * (conj (f (2*r)) * g (2*r))) := by
  let p := Complex.I * cis (r * (2 * I.center))
  have hp : conj p * p = 1 := by
    have hn : ‖p‖ = 1 := by
      simp only [p, norm_mul, Complex.norm_I, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
    rw [Complex.conj_mul', hn]
    norm_num
  let d : ℂ := Real.sqrt (2*c.hbar*r)
  have ht : 0 < 2*c.hbar*r := mul_pos (mul_pos (by norm_num) c.quantum) hr
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ht).ne'
  have hdconj : conj d = d := Complex.conj_ofReal _
  have hd2 : d^2 = 2 * (c.hbar : ℂ) * (r : ℂ) := by
    dsimp only [d]
    exact_mod_cast Real.sq_sqrt ht.le
  change _ * (conj (4 * p * f (2*r) / d) * (4 * p * g (2*r) / d)) = _
  calc
    _ = (r : ℂ)^2 * ((16 / d^2) * (conj p * p) * (conj (f (2*r)) * g (2*r))) := by
      simp only [map_div₀, map_mul, map_ofNat, hdconj]
      field_simp [hd]
      ring
    _ = _ := by
      rw [hp, mul_one, hd2]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne', Complex.ofReal_ne_zero.mpr hr.ne']
      ring

/-- The normalized scalar dipole amplitude preserves the full frozen
complex Gram, with mutual orthogonality for distinct angular dipoles. -/
theorem scalarDipoleAmplitude_gram (c : Constants) (H : Harmonics) (I : Band) (i j : Fin 3)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    pairAmp (scalarDipoleAmplitude c H I i f) (scalarDipoleAmplitude c H I j g) =
      (if i = j then 1 else 0) * ((2 / (c.hbar : ℂ)) *
        ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 f ξ) * transform1 g ξ)) := by
  let F := transform1 (dipoleLine f)
  let G := transform1 (dipoleLine g)
  have hhF := scalarDipoleAmplitude_admissible c H I i hf hfs
  have hhG := scalarDipoleAmplitude_admissible c H I j hg hgs
  unfold scalarDipoleAmplitude at hhF hhG ⊢
  rw [dipoleLift_pair H i j _ _ hhF hhG, ← dipoleLine_complex_gram hf hg hfs hgs]
  congr 1
  let Q (ξ : ℝ) := (ξ : ℂ) * (conj (F ξ) * G ξ)
  have h : (∫ r in Ioi (0 : ℝ), (r : ℂ)^2 *
      (conj (dipoleRadial c I F r) * dipoleRadial c I G r)) =
      (4 / (c.hbar : ℂ)) * ∫ r in Ioi (0 : ℝ), Q (2*r) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => dipoleRadial_pair c I F G hr
  rw [h, integral_comp_mul_left_Ioi Q 0 (by norm_num : (0 : ℝ) < 2)]
  simp only [mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, Q, F, G]
  ring

private theorem frequencyDipole_bound (f : ℝ → ℂ) (a M : ℝ) (ha : a < 2)
    (hb : ∀ r > 0, r^a * ‖f r‖ ≤ M) {ξ : ℝ} (hξ : 0 < ξ) :
    ξ^a * ‖positiveFrequencyDipole f ξ‖ ≤ M + 2 * (M / (2-a)) := by
  let w (t : ℝ) : ℂ := (Real.exp (-2*t) : ℂ) * f (Real.exp (-t) * ξ)
  let p := ξ^a
  have hp : 0 ≤ p := Real.rpow_nonneg hξ.le _
  have ht : a - 2 < 0 := sub_neg.mpr ha
  have hi : IntegrableOn (fun t : ℝ => Real.exp ((a-2)*t) * M) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi ht 0).mul_const M
  have hA : p * ‖∫ t in Ioi (0 : ℝ), w t‖ ≤ M/(2-a) := by
    nth_rw 1 [← abs_of_nonneg hp, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul,
      ← integral_const_mul]
    have hcalc : (∫ t in Ioi (0 : ℝ), Real.exp ((a-2)*t) * M) = M/(2-a) := by
      rw [integral_mul_const, integral_exp_mul_Ioi ht, mul_zero, Real.exp_zero]
      field_simp [show a-2 ≠ 0 by linarith, show 2-a ≠ 0 by linarith]
      ring
    rw [← hcalc]
    refine norm_integral_le_of_norm_le hi (ae_of_all _ fun t => ?_)
    change ‖(p : ℂ) * w t‖ ≤ _
    have hw : Real.exp ((a-2)*t) * (Real.exp (-t) * ξ)^a = p * Real.exp (-2*t) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hξ.le, ← Real.exp_mul, ← mul_assoc,
        ← Real.exp_add, show (a-2)*t + -t*a = -2*t by ring, mul_comm]
    calc
      _ = (p * Real.exp (-2*t)) * ‖f (Real.exp (-t) * ξ)‖ := by
        simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
          abs_of_pos (Real.exp_pos _)]
        ring
      _ = Real.exp ((a-2)*t) * ((Real.exp (-t) * ξ)^a * ‖f (Real.exp (-t) * ξ)‖) := by
        rw [← mul_assoc, hw]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ (mul_pos (Real.exp_pos _) hξ))
        (Real.exp_pos _).le
  change p * ‖f ξ - 2 * ∫ t in Ioi (0 : ℝ), w t‖ ≤ _
  calc
    _ ≤ p * (‖f ξ‖ + ‖(2 : ℂ) * ∫ t in Ioi (0 : ℝ), w t‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp
    _ = p * ‖f ξ‖ + 2 * (p * ‖∫ t in Ioi (0 : ℝ), w t‖) := by
      simp only [norm_mul, Complex.norm_ofNat]
      ring
    _ ≤ _ := add_le_add (hb ξ hξ) (mul_le_mul_of_nonneg_left hA (by norm_num))

private theorem schwartz_frequencyDipole_energy_tail (f : 𝓢(ℝ, ℂ))
    (hm : Measurable (positiveFrequencyDipole f)) :
    IntegrableOn (fun ξ : ℝ => ξ^2 * ‖positiveFrequencyDipole f ξ‖^2) (Ioi 1) := by
  let M := (SchwartzMap.seminorm ℝ 0 0) f + (SchwartzMap.seminorm ℝ 2 0) f
  have hMb (r : ℝ) (hr : 0 < r) : r^(7/4 : ℝ) * ‖f r‖ ≤ M := by
    by_cases h : r ≤ 1
    · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hr.le h (by norm_num))).trans
        ((f.norm_le_seminorm ℝ r).trans (le_add_of_nonneg_right (apply_nonneg _ _)))
    · have hp := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num : (7/4 : ℝ) ≤ 2)
      rw [Real.rpow_two] at hp
      refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ?_
      have hs := f.norm_pow_mul_le_seminorm ℝ 2 r
      rw [Real.norm_of_nonneg hr.le] at hs
      exact hs.trans (le_add_of_nonneg_left (apply_nonneg _ _))
  have hLarge (r : ℝ) (hr : 0 < r) : r^(7/4 : ℝ) * ‖positiveFrequencyDipole f r‖ ≤ 9*M := by
    have h := frequencyDipole_bound f (7/4) M (by norm_num) hMb hr
    norm_num at h
    linarith
  have hmK : Measurable (fun ξ : ℝ => ξ^2 * ‖positiveFrequencyDipole f ξ‖^2) :=
    (measurable_id.pow_const 2).mul (hm.norm.pow_const 2)
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2 : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 1)).const_mul ((9*M)^2)
  refine hi.mono' hmK.aestronglyMeasurable ?_
  apply (ae_restrict_iff' measurableSet_Ioi).2
  exact ae_of_all _ fun r hr => by
    have hr0 : 0 < r := zero_lt_one.trans hr
    have he : r^(-3/2 : ℝ) * (r^(7/4 : ℝ))^2 = r^2 := by
      rw [← Real.rpow_mul_natCast hr0.le, ← Real.rpow_add hr0, ← Real.rpow_two]
      norm_num
    change ‖r^2 * ‖positiveFrequencyDipole f r‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← he]
    calc
      _ = (r^(-3/2 : ℝ)) * ((r^(7/4 : ℝ)) * ‖positiveFrequencyDipole f r‖)^2 := by ring
      _ ≤ (r^(-3/2 : ℝ)) * (9*M)^2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hr0.le _) (norm_nonneg _))
            (hLarge r hr0) 2) (Real.rpow_nonneg hr0.le _)
      _ = _ := mul_comm _ _

private theorem dipoleLine_energy_integrable {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) :
    IntegrableOn (fun ξ : ℝ => ξ^2 * ‖transform1 (dipoleLine g) ξ‖^2) (Ioi 0) := by
  obtain ⟨F, hF⟩ := transform1_schwartz hg hs
  have hgL : Integrable g := hg.continuous.integrable_of_hasCompactSupport hs
  have hm := (transform1_of_integrable_continuous
    (dipoleLine_integrable hg.continuous hgL)).measurable
  have hFmeas : Measurable (positiveFrequencyDipole F) := by
    rw [hF, show positiveFrequencyDipole (transform1 g) = transform1 (dipoleLine g) from
      funext (fun ξ => (transform1_dipoleLine hg.continuous hgL ξ).symm)]
    exact hm
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hh : IntegrableOn (fun ξ : ℝ => ξ * ‖transform1 (dipoleLine g) ξ‖^2) (Ioc 0 1) :=
      (dipoleLine_weighted_integrable hg hs).mono_set (fun _ hx => hx.1)
    have hq : Measurable (fun ξ : ℝ => ξ^2 * ‖transform1 (dipoleLine g) ξ‖^2) :=
      (measurable_id.pow_const 2).mul (hm.norm.pow_const 2)
    refine hh.mono' hq.aestronglyMeasurable ?_
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact ae_of_all _ fun r hr => by
      change r ∈ Ioc (0 : ℝ) 1 at hr
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2)])
        (sq_nonneg _)
  · simpa only [hF, transform1_dipoleLine hg.continuous hgL] using
      schwartz_frequencyDipole_energy_tail F hFmeas

private theorem dipoleLift_toEnergy (c : Constants) (H : Harmonics) (i : Fin 3) (R : ℝ → ℂ) :
    toEnergy c (dipoleLift H i R) = dipoleLift H i (fun r => Real.sqrt (c.hbar*r) • R r) := by
  funext k a
  rcases a with ⟨u,v⟩ | a
  · change Real.sqrt (c.hbar*‖k‖) • (0 : ℂ) = 0
    exact smul_zero _
  · cases a
    let w := Real.sqrt (c.hbar*‖k‖)
    change w • ((dipoleDirection H i k : ℂ) * R ‖k‖) =
      (dipoleDirection H i k : ℂ) * (w • R ‖k‖)
    simp only [Complex.real_smul]
    ring

/-- The reconstructed dipole has finite energy for every smooth compact input. -/
theorem scalarDipoleAmplitude_finiteEnergy (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    Amplitude (toEnergy c (scalarDipoleAmplitude c H I i g)) := by
  let F := transform1 (dipoleLine g)
  have hi := dipoleLine_integrable hg.continuous (hg.continuous.integrable_of_hasCompactSupport hs)
  have hm := dipoleRadial_measurable c I (transform1_of_integrable_continuous hi).measurable
  unfold scalarDipoleAmplitude
  rw [dipoleLift_toEnergy]
  apply dipoleLift_amplitude H i ((by fun_prop : Measurable (fun r => Real.sqrt (c.hbar*r))).smul hm)
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun r : ℝ => r^2 * ‖F r‖^2) 0
    (by norm_num : (0 : ℝ) < 2)).2 (by simpa using dipoleLine_energy_integrable hg hs)
  refine (h.const_mul 2).congr ?_
  apply (ae_restrict_iff' measurableSet_Ioi).2
  exact ae_of_all _ fun r hr => by
    have hr0 : 0 < r := hr
    change 2 * ((2*r)^2 * ‖F (2*r)‖^2) = r^2 * ‖Real.sqrt (c.hbar*r) • dipoleRadial c I F r‖^2
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ = (c.hbar*r) * ((4/c.hbar) * ((2*r) * ‖F (2*r)‖^2)) := by
        field_simp [c.quantum.ne']
        ring
      _ = Real.sqrt (c.hbar*r)^2 * (r^2 * ‖dipoleRadial c I F r‖^2) := by
        rw [Real.sq_sqrt (mul_nonneg c.quantum.le hr0.le), dipoleRadial_normSq c I F hr0]
      _ = _ := by ring

/-- The scalar profile with only one degree-one harmonic component. -/
def scalarDipoleProfile (i : Fin 3) (g : ℝ → ℝ) : Profile := by
  classical
  exact fun j => if j = scalarDipoleMode i then g else 0

/-- The diagonal Gram uses the same Fourier pairing and factor as the
frozen mode inverse at the fixed mark. -/
theorem scalarDipoleAmplitude_modeGram (c : Constants) (H : Harmonics) (I : Band) (i : Fin 3)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    pairAmp (scalarDipoleAmplitude c H I i f) (scalarDipoleAmplitude c H I i g) =
      2 * modeFourierPair (transformShape (scalarDipoleProfile i f))
        (transformShape (scalarDipoleProfile i g)) (scalarDipoleMode i) / c.hbar := by
  rw [scalarDipoleAmplitude_gram c H I i i hf hg hfs hgs]
  have ht (u : ℝ → ℝ) : transformShape (scalarDipoleProfile i u) (scalarDipoleMode i) = u := by
    simp [transformShape, scalarDipoleProfile, scalarDipoleMode]
  simp only [ite_true, one_mul, modeFourierPair, ht, mul_assoc]
  ring

/-- The energy amplitudes also have zero pairing between distinct scalar dipoles. -/
theorem scalarDipoleAmplitude_energyOrthogonal (c : Constants) (H : Harmonics) (I : Band)
    {i j : Fin 3} (hij : i ≠ j) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    pairAmp (toEnergy c (scalarDipoleAmplitude c H I i f))
      (toEnergy c (scalarDipoleAmplitude c H I j g)) = 0 := by
  have hF := scalarDipoleAmplitude_finiteEnergy c H I i hf hfs
  have hG := scalarDipoleAmplitude_finiteEnergy c H I j hg hgs
  unfold scalarDipoleAmplitude at hF hG ⊢
  simp only [dipoleLift_toEnergy] at hF hG ⊢
  rw [dipoleLift_pair H i j _ _ hF hG]
  simp [hij]

end QG.Scalar.Laboratory
