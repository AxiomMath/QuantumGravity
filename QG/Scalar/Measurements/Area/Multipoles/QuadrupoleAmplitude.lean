import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAngular
import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram

/-! Physical momentum amplitudes for the five scalar degree-two rows. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private dipoleRadial dipoleRadial_measurable dipoleRadial_weight dipoleRadial_pair
  radialWeighted_integrable transform1_of_integrable_continuous dipolePolar_complex
  from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction

private def quadrupoleDirection (H : Harmonics) (i : Fin 5) (k : Space3) : ℝ :=
  H.atMode (scalarQuadrupoleMode i) (‖k‖⁻¹ • k)

private theorem quadrupoleDirection_measurable (H : Harmonics) (i : Fin 5) :
    Measurable (quadrupoleDirection H i) := by
  have h : Continuous (H.atMode (scalarQuadrupoleMode i)) := (H.smooth 2 i 0).continuous
  exact h.measurable.comp (measurable_norm.inv.smul measurable_id)

private theorem quadrupoleDirection_polar (H : Harmonics) (i : Fin 5)
    (n : Angle) {r : ℝ} (hr : 0 < r) :
    quadrupoleDirection H i (r • n.val) = H.atMode (scalarQuadrupoleMode i) n.val := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  unfold quadrupoleDirection
  rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem quadrupoleAngular_orthonormal (H : Harmonics) (i j : Fin 5) :
    (∫ n : Angle, H.atMode (scalarQuadrupoleMode i) n.val *
      H.atMode (scalarQuadrupoleMode j) n.val ∂solid) = if i = j then 1 else 0 := by
  have h := H.orthogonal 2 2 i j
  simpa only [Harmonics.atMode, scalarQuadrupoleMode, eq_self, true_and, Fin.val_inj] using h

private def quadrupoleLift (H : Harmonics) (i : Fin 5) (R : ℝ → ℂ) : Amp :=
  fun k => Sum.elim (fun _ => 0) (fun _ => (quadrupoleDirection H i k : ℂ) * R ‖k‖)

/-- The zero-extended scalar wave reconstructed from the real quadrupole profile. -/
def scalarQuadrupoleAmplitude (c : Constants) (H : Harmonics) (I : Band) (i : Fin 5)
    (g : ℝ → ℝ) : Amp :=
  quadrupoleLift H i (dipoleRadial c I (transform1 (scalarQuadrupoleLine I g)))

/-- The physical scalar component at the original Cauchy mark. -/
theorem scalarQuadrupoleAmplitude_scalar (c : Constants) (H : Harmonics) (I : Band) (i : Fin 5)
    (g : ℝ → ℝ) (k : Space3) :
    scalarQuadrupoleAmplitude c H I i g k sc =
      (4 : ℂ) * Complex.I * (H.atMode (scalarQuadrupoleMode i) (‖k‖⁻¹ • k) : ℂ) *
        cis (‖k‖ * (2*I.center)) * transform1 (scalarQuadrupoleLine I g) (2*‖k‖) /
          Real.sqrt (2*c.hbar*‖k‖) := by
  unfold scalarQuadrupoleAmplitude quadrupoleLift sc quadrupoleDirection dipoleRadial
  dsimp only [Sum.elim_inr]
  ring

/-- All tensor components of the scalar quadrupole amplitude vanish. -/
theorem scalarQuadrupoleAmplitude_tensor (c : Constants) (H : Harmonics) (I : Band) (i : Fin 5)
    (g : ℝ → ℝ) (k : Space3) (a b : Axis) : scalarQuadrupoleAmplitude c H I i g k (tt a b) = 0 := rfl


private theorem quadrupoleLift_scalar (H : Harmonics) (i : Fin 5) (R : ℝ → ℂ) (k : Space3) :
    quadrupoleLift H i R k sc = (quadrupoleDirection H i k : ℂ) * R ‖k‖ := rfl

private theorem quadrupoleLift_tensor (H : Harmonics) (i : Fin 5) (R : ℝ → ℂ)
    (k : Space3) (a b : Axis) : quadrupoleLift H i R k (tt a b) = 0 := rfl

private theorem quadrupoleLift_polar (H : Harmonics) (i : Fin 5) (R : ℝ → ℂ)
    (n : Angle) {r : ℝ} (hr : 0 < r) :
    quadrupoleLift H i R (r • n.val) sc = (H.atMode (scalarQuadrupoleMode i) n.val : ℂ) * R r := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  rw [quadrupoleLift_scalar, quadrupoleDirection_polar H i n hr,
    norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le]

private theorem quadrupoleLift_measurable (H : Harmonics) (i : Fin 5) {R : ℝ → ℂ}
    (hR : Measurable R) : Measurable (fun k => quadrupoleLift H i R k sc) :=
  (Complex.continuous_ofReal.measurable.comp (quadrupoleDirection_measurable H i)).mul
    (hR.comp measurable_norm)

set_option maxHeartbeats 500000 in
private theorem quadrupoleLift_amplitude (H : Harmonics) (i : Fin 5) {R : ℝ → ℂ}
    (hm : Measurable R) (hR : IntegrableOn (fun r : ℝ => r^2 * ‖R r‖^2) (Ioi 0)) :
    Amplitude (quadrupoleLift H i R) := by
  constructor
  · intro a
    rcases a with ⟨u,v⟩ | a
    · change MemLp (fun _ : Space3 => (0 : ℂ)) 2 volume
      exact MemLp.zero
    cases a
    apply (memLp_two_iff_integrable_sq_norm (quadrupoleLift_measurable H i hm).aestronglyMeasurable).2
    let V : Space3 → ℝ := fun k => ‖quadrupoleLift H i R k sc‖^2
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
    have ha : Continuous (fun n : Angle => (H.atMode (scalarQuadrupoleMode i) n.val)^2) :=
      (((H.smooth 2 i 0).continuous : Continuous (H.atMode (scalarQuadrupoleMode i))).comp
        continuous_subtype_val).pow 2
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    have hA := ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := solid)
    have hP := hA.mul_prod (radialWeighted_integrable hR)
    exact hP.congr (ae_of_all _ fun p => by
      change (H.atMode (scalarQuadrupoleMode i) p.1.val)^2 * ‖R p.2.val‖^2 =
        V (p.2.val • p.1.val)
      have hp : 0 < p.2.val := p.2.property
      change _ = ‖quadrupoleLift H i R (p.2.val • p.1.val) sc‖^2
      rw [quadrupoleLift_polar H i R p.1 hp, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs])
  · exact ae_of_all _ fun k => by
      simp only [Screen, quadrupoleLift_tensor, Finset.sum_const_zero, mul_zero, and_true, implies_true]

/-- Ordinary amplitude admissibility for the reconstructed quadrupole, with the
Lebesgue momentum norm and the transverse-traceless screen condition. -/
theorem scalarQuadrupoleAmplitude_admissible (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    Amplitude (scalarQuadrupoleAmplitude c H I i g) := by
  have hi := scalarQuadrupoleLine_integrable I hg hs
  exact quadrupoleLift_amplitude H i
    (dipoleRadial_measurable c I (transform1_of_integrable_continuous hi).measurable)
    (dipoleRadial_weight c I (scalarQuadrupoleLine_weighted_integrable I hg hs))

private theorem quadrupoleLift_pair (H : Harmonics) (i j : Fin 5) (R S : ℝ → ℂ)
    (hR : Amplitude (quadrupoleLift H i R)) (hS : Amplitude (quadrupoleLift H j S)) :
    pairAmp (quadrupoleLift H i R) (quadrupoleLift H j S) =
      (if i = j then 1 else 0) * ∫ r in Ioi (0 : ℝ), (r : ℂ)^2 * (conj (R r) * S r) := by
  let F := quadrupoleLift H i R
  let G := quadrupoleLift H j S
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
        simp only [F, quadrupoleLift_tensor, map_zero, zero_mul]
      · exact False.elim (ha (by cases a; rfl))
  change pairAmp F G = _
  rw [hp, dipolePolar_complex hi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have Hinner : (∫ n : Angle, conj (F (r • n.val) sc) * G (r • n.val) sc ∂solid) =
      (if i = j then 1 else 0) * (conj (R r) * S r) := by
    let X (n : Angle) := H.atMode (scalarQuadrupoleMode i) n.val
    let Y (n : Angle) := H.atMode (scalarQuadrupoleMode j) n.val
    calc
      _ = ∫ n : Angle, ((X n * Y n : ℝ) : ℂ) * (conj (R r) * S r) ∂solid := by
        apply integral_congr_ae
        exact ae_of_all _ fun n => by
          dsimp only [F, G, X, Y]
          rw [quadrupoleLift_polar H i R n hr, quadrupoleLift_polar H j S n hr]
          simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
      _ = _ := by
        rw [integral_mul_const]
        have hh : Integrable (fun n : Angle => X n * Y n) solid := by
          let : IsFiniteMeasure solid := by unfold solid; infer_instance
          have hX : Continuous X := (H.smooth 2 i 0).continuous.comp continuous_subtype_val
          have hY : Continuous Y := (H.smooth 2 j 0).continuous.comp continuous_subtype_val
          exact (hX.mul hY).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have he := Complex.ofRealCLM.integral_comp_comm hh
        change (∫ n, ((X n * Y n : ℝ) : ℂ) ∂solid) =
          ((∫ n, X n * Y n ∂solid : ℝ) : ℂ) at he
        rw [he, show (∫ n, X n * Y n ∂solid) = _ from quadrupoleAngular_orthonormal H i j]
        split_ifs <;> norm_num
  dsimp only
  rw [Hinner]
  ring

/-- The normalized scalar quadrupole amplitude preserves the full frozen
complex Gram, with mutual orthogonality for distinct angular quadrupoles. -/
theorem scalarQuadrupoleAmplitude_gram (c : Constants) (H : Harmonics) (I : Band) (i j : Fin 5)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : tsupport f ⊆ I.range) (hgs : tsupport g ⊆ I.range) :
    pairAmp (scalarQuadrupoleAmplitude c H I i f) (scalarQuadrupoleAmplitude c H I j g) =
      (if i = j then 1 else 0) * ((2 / (c.hbar : ℂ)) *
        ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 f ξ) * transform1 g ξ)) := by
  let F := transform1 (scalarQuadrupoleLine I f)
  let G := transform1 (scalarQuadrupoleLine I g)
  have hhF := scalarQuadrupoleAmplitude_admissible c H I i hf hfs
  have hhG := scalarQuadrupoleAmplitude_admissible c H I j hg hgs
  unfold scalarQuadrupoleAmplitude at hhF hhG ⊢
  rw [quadrupoleLift_pair H i j _ _ hhF hhG, ← scalarQuadrupoleLine_complex_gram I hf hg hfs hgs]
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

end QG.Scalar.Laboratory
