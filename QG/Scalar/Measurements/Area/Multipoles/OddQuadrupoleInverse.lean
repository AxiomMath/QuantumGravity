import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverseRadial
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVertexTrace

/-! The finite-energy odd quadrupole inverse at the certified physical mark. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ComplexConjugate ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private compact_iteratedDeriv from QG.Scalar.Measurements.Area.Modular.AreaInverse
open private fourierFactor dipole_mark_characteristic_eq from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private dipole_compact_profile from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission
open private dipoleRadial dipoleRadial_measurable dipoleRadial_weight
  radialWeighted_integrable transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private conj_cis dipole_density_constant dipole_fourier_constant from QG.Scalar.Measurements.Area.Multipoles.DipolePairing
open private oddQuadrupoleHarmonic_contDiffAt oddQuadrupolePhysicalWeight_zero
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePhysicalWeight
open private oddQuadraticScreen quadrupoleMatrix quadrupoleMatrix_symm
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
open private trace_mul_crossMatrix_eq_zero from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option maxHeartbeats 800000

/-- A shape with one of the five canonical odd quadrupole rows. -/
def oddQuadrupoleProfile (j : Fin 5) (g : ℝ → ℝ) : Profile := by
  classical
  exact fun i => if i = oddQuadrupoleMode j then g else 0

theorem smoothList_oddQuadrupoleProfile (j : Fin 5) {I : Band} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    smoothList (oddQuadrupoleProfile j g) I.range := by
  classical
  have hc := dipole_compact_profile hs
  refine ⟨⟨tsupport g, hc, hs, ?_⟩, ?_, ?_⟩
  · intro i
    by_cases hi : i = oddQuadrupoleMode j <;> simp [oddQuadrupoleProfile, hi]
  · intro i n
    by_cases hi : i = oddQuadrupoleMode j
    · simp only [oddQuadrupoleProfile, hi, ite_true]
      exact hg.of_le (by simp)
    · rw [oddQuadrupoleProfile, ite_eq_right hi]
      exact contDiff_const
  · intro n m
    rw [tsum_eq_single (oddQuadrupoleMode j)]
    · simp only [oddQuadrupoleProfile, ite_true]
      have hi : Integrable (fun r => (iteratedDeriv n g r)^2) := by
        apply ((hg.continuous_iteratedDeriv n (by simp)).pow 2).integrable_of_hasCompactSupport
        simpa only [pow_two] using
          (compact_iteratedDeriv hc n).mul_right (f' := iteratedDeriv n g)
      exact (hi.const_mul ((((oddQuadrupoleMode j).degree : ℝ) + 1)^m)).lintegral_lt_top
    · intro i hi
      simp [oddQuadrupoleProfile, hi]

private def oddQuadrupoleDirection (H : Harmonics) (j : Fin 5) (k : Space3) : Mat3 :=
  tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)

private def oddQuadrupoleLift (H : Harmonics) (j : Fin 5) (R : ℝ → ℂ) : Amp :=
  fun k => Sum.elim (fun i => (oddQuadrupoleDirection H j k i.1 i.2 : ℂ) * R ‖k‖)
    (fun _ => 0)

/-- The odd quadrupole amplitude reconstructed at the mark of the original band. -/
def oddQuadrupoleAmplitude (c : Constants) (H : Harmonics) (I : Band) (j : Fin 5)
    (g : ℝ → ℝ) : Amp :=
  oddQuadrupoleLift H j (dipoleRadial c I (transform1 (oddQuadrupoleLine I g)))

private theorem oddQuadrupoleDirection_continuousOn (H : Harmonics) (j : Fin 5) (a b : Axis) :
    ContinuousOn (fun k => oddQuadrupoleDirection H j k a b) ({(0 : Space3)}ᶜ) := by
  intro k hk
  have hk₀ : k ≠ 0 := by simpa using hk
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk₀
  let d (x : Space3) := ‖x‖⁻¹ • x
  have hdir : ContinuousAt d k :=
    (continuous_norm.continuousAt.inv₀ hn).smul continuousAt_id
  have ht : ContinuousAt (fun n => tensorHarmonic H (oddQuadrupoleMode j) n a b) (d k) :=
    (@oddQuadrupoleHarmonic_contDiffAt 0 H j (d k)
      (smul_ne_zero (inv_ne_zero hn) hk₀) a b).continuousAt
  exact (ht.comp' (f := d) hdir).continuousWithinAt

private theorem oddQuadrupoleLift_screen (H : Harmonics) (j : Fin 5) (R : ℝ → ℂ)
    {k : Space3} (hk : k ≠ 0) : Screen k (oddQuadrupoleLift H j R k) := by
  let n := ‖k‖⁻¹ • k
  let A := (2 : ℝ) • quadrupoleMatrix H j
  let P := TTproject n A
  let E := crossMatrix n * P
  let S := oddQuadrupoleDirection H j k
  have hn : ‖n‖ = 1 := by
    rw [show n = ‖k‖⁻¹ • k from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  have hA : Aᵀ = A := by
    rw [show A = (2 : ℝ) • quadrupoleMatrix H j from rfl, transpose_smul,
      (quadrupoleMatrix_symm H j).eq]
  have hE : Eᵀ = E := crossMatrix_ttproject_symm n hn A hA
  have hTr : E.trace = 0 := by
    change (crossMatrix n * P).trace = 0
    rw [trace_mul_comm]
    exact trace_mul_crossMatrix_eq_zero n P (ttproject_transpose n hn A hA)
  have hN : E *ᵥ (fun a => n a) = 0 := by
    change (crossMatrix n * P) *ᵥ (fun a => n a) = 0
    rw [← Matrix.mulVec_mulVec, ttproject_mul_normal n hn A, Matrix.mulVec_zero]
  have hS : S = Real.sqrt (1 / 12) • ((2 : ℝ)⁻¹ • (E + Eᵀ)) :=
    oddQuadrupole_tensorHarmonic_eq H j n
  rw [hE, ← two_smul ℝ E, smul_smul (2 : ℝ)⁻¹ (2 : ℝ) E,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hS
  have hSym : Sᵀ = S := by rw [hS, transpose_smul, hE]
  have hSTr : S.trace = 0 := by rw [hS, trace_smul, hTr, smul_zero]
  have hSN : S *ᵥ (fun a => n a) = 0 := by rw [hS, smul_mulVec, hN, smul_zero]
  have hK : ‖k‖ • n = k := by
    dsimp only [n]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), one_smul]
  refine ⟨fun a b => ?_, ?_, fun b => ?_⟩
  · have h : S b a = S a b := congrFun (congrFun hSym a) b
    change (S a b : ℂ) * R ‖k‖ = (S b a : ℂ) * R ‖k‖
    rw [h]
  · change (∑ a : Axis, (S a a : ℂ) * R ‖k‖) = 0
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, show (∑ a : Axis, S a a) = 0 from hSTr]
    simp
  · have hR : (∑ a : Axis, k a * S a b) = 0 := by
      have he (a : Axis) : k a = ‖k‖ * n a := by
        simpa only [PiLp.smul_apply, smul_eq_mul] using
          (congrArg (fun x : Space3 => x a) hK).symm
      simp only [he, mul_assoc, ← Finset.mul_sum]
      have h := congrFun hSN b
      change (∑ a : Axis, S b a * n a) = 0 at h
      have he' (a : Axis) : S a b = S b a := congrFun (congrFun hSym b) a
      simp only [he', mul_comm (n _), h, mul_zero]
    change (∑ a : Axis, (k a : ℂ) * ((S a b : ℂ) * R ‖k‖)) = 0
    simp only [← mul_assoc, ← Complex.ofReal_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
      hR, Complex.ofReal_zero, zero_mul]

private theorem oddQuadrupoleLift_amplitude (H : Harmonics) (j : Fin 5) {R : ℝ → ℂ}
    (hm : Measurable R) (hR : IntegrableOn (fun r : ℝ => r^2 * ‖R r‖^2) (Ioi 0)) :
    Amplitude (oddQuadrupoleLift H j R) := by
  constructor
  · rintro (⟨a,b⟩ | ⟨⟩)
    · let V : Space3 → ℂ := fun k => (oddQuadrupoleDirection H j k a b : ℂ) * R ‖k‖
      change MemLp V 2 volume
      have hc := oddQuadrupoleDirection_continuousOn H j a b
      have hm' := hc.aemeasurable (μ := (volume : Measure Space3)) (measurableSet_singleton _).compl
      rw [restrict_compl_singleton] at hm'
      have ha : AEMeasurable V :=
        (Complex.continuous_ofReal.measurable.comp_aemeasurable hm').mul
          (hm.comp measurable_norm).aemeasurable
      apply (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).2
      suffices hi : IntegrableOn (fun k => ‖V k‖^2) ({(0 : Space3)}ᶜ) volume by
        simpa only [IntegrableOn, restrict_compl_singleton] using hi
      let e := (homeomorphUnitSphereProd Space3).toMeasurableEquiv
      have he := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
      have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
      rw [hd] at he
      apply (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).2
      apply ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding
        (g := (fun k => ‖V k‖^2) ∘ Subtype.val)).1
      let F (n : Angle) := tensorHarmonic H (oddQuadrupoleMode j) n.val a b
      have hF : Continuous F := by
        apply continuous_iff_continuousAt.mpr
        intro n
        have hn : n.val ≠ 0 := by
          have h := mem_sphere_zero_iff_norm.mp n.property
          exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
        exact ((@oddQuadrupoleHarmonic_contDiffAt 0 H j n.val hn a b).continuousAt.comp
          continuous_subtype_val.continuousAt)
      let : IsFiniteMeasure solid := by unfold solid; infer_instance
      have hA := (hF.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        (μ := solid)
      refine (hA.mul_prod (radialWeighted_integrable hR)).congr (ae_of_all _ fun p => ?_)
      change (F p.1)^2 * ‖R p.2.val‖^2 = ‖V (p.2.val • p.1.val)‖^2
      have hp : 0 < p.2.val := p.2.property
      have hn := mem_sphere_zero_iff_norm.mp p.1.property
      simp only [V, oddQuadrupoleDirection, norm_smul, hn, mul_one, Real.norm_of_nonneg hp.le,
        smul_smul, inv_mul_cancel₀ hp.ne', one_smul, F, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    · exact MemLp.zero
  · filter_upwards [(volume : Measure Space3).ae_ne 0] with k hk
    exact oddQuadrupoleLift_screen H j R hk

theorem oddQuadrupoleAmplitude_amplitude (c : Constants) (H : Harmonics) (I : Band) (j : Fin 5)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) :
    Amplitude (oddQuadrupoleAmplitude c H I j g) := by
  obtain ⟨hI,hW⟩ := oddQuadrupoleLine_weighted_integrable I hg hs
  exact oddQuadrupoleLift_amplitude H j
    (dipoleRadial_measurable c I (transform1_of_integrable_continuous hI).measurable)
    (dipoleRadial_weight c I hW)

private theorem oddQuadrupoleAmplitude_integrand (c : Constants) (H : Harmonics)
    (I : Band) (j : Fin 5) (z : Amp) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ I.range) {k : Space3} (hk : k ≠ 0) :
    oddQuadrupolePhysicalWeight c H j (2 * I.center) z k * oddQuadrupolePositiveTransform g k =
      (c.hbar : ℂ) * Complex.I *
        conj (∑ i : Component, conj (z k i) * oddQuadrupoleAmplitude c H I j g k i) := by
  let ρ := ‖k‖
  let T := 2 * I.center
  let D : ℂ := Real.sqrt (2 * c.hbar * ρ)
  let F := transform1 (oddQuadrupoleLine I g) (2 * ρ)
  let S := oddQuadrupoleDirection H j k
  let M := ∑ a : Axis, ∑ b : Axis, z k (tt a b) * (S a b : ℂ)
  have hρ : 0 < ρ := norm_pos_iff.mpr hk
  have hc := congrArg Complex.ofReal dipole_fourier_constant
  push_cast at hc
  have hd := congrArg Complex.ofReal (dipole_density_constant c ρ hρ)
  push_cast at hd
  have hL : oddQuadrupolePhysicalWeight c H j T z k * oddQuadrupolePositiveTransform g k =
        4 * ((c.hbar : ℂ) / D) * M * cis (-(ρ*T)) * conj F := by
    rw [oddQuadrupolePhysicalWeight, oddQuadrupolePositiveTransform_eq_line I hg hs,
      dipole_mark_characteristic_eq]
    change (fourierFactor : ℂ) * ((solid.real univ : ℂ) * cis (ρ * (-T))) *
      (Real.sqrt (c.hbar*ρ) / (Real.sqrt 2 * ρ) : ℝ) * M *
      ((Real.sqrt (2 * Real.pi) : ℂ) * conj F) = _
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    rw [hd, mul_neg]
    calc
      _ = ((fourierFactor : ℂ) * (solid.real univ : ℂ) * Real.sqrt (2 * Real.pi)) *
          ((c.hbar : ℂ) / D) * M * cis (-(ρ*T)) * conj F := by ring
      _ = _ := by rw [hc]
  have hR : conj (∑ i : Component, conj (z k i) * oddQuadrupoleAmplitude c H I j g k i) =
      M * (4 * (-Complex.I * cis (-(ρ*T))) * conj F / D) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, map_sum,
      oddQuadrupoleAmplitude, oddQuadrupoleLift, Sum.elim_inl, Sum.elim_inr,
      mul_zero, Finset.sum_const_zero, add_zero, map_mul, starRingEnd_self_apply,
      Complex.conj_ofReal, dipoleRadial, map_div₀, map_ofNat, Complex.conj_I, conj_cis]
    dsimp only [M, S, D, F, T, ρ]
    simp only [Finset.sum_mul, ← mul_assoc, tt]
  rw [hL, hR]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem oddQuadrupoleAmplitude_modeFlux (c : Constants) (H : Harmonics) (I : Band) (j : Fin 5)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range)
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) :
    let flux := fun r => deriv (Canonical.FlatCone.profile c H z U (oddQuadrupoleMode j)) r *
      tensorT g r
    IntegrableOn flux (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), flux r) =
      c.hbar * (pairAmp z (oddQuadrupoleAmplitude c H I j g)).im := by
  intro flux
  obtain ⟨s,t,hs₀,hst,hSupp⟩ := hz.2.2
  let w := oddQuadrupolePhysicalWeight c H j (2 * I.center) z
  have hw : ContDiff ℝ ∞ w := by
    obtain ⟨_,_,_,_,hw,_⟩ := oddQuadrupolePhysicalWeight_annular c H j (2 * I.center) hz
    exact hw
  have hwSupp (k : Space3) (hk : k ∉ momentumAnnulus s t) : w k = 0 :=
    oddQuadrupolePhysicalWeight_zero c H j (2 * I.center) z (hSupp k hk)
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hleft (r : ℝ) (hr : r ≤ I.A) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.not_ge hr)
  have hright (r : ℝ) (hr : I.B ≤ r) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.not_ge hr)
  obtain ⟨hInt, hFlux⟩ := oddQuadrupoleMatchedFlux_of_trace_eq c H z U j hs₀ hst hw hwSupp
    (oddQuadrupoleProfile_eq_annularTrace hz hU H j hs₀ hSupp) hg.continuous hA hleft hright
  refine ⟨hInt, hFlux.trans ?_⟩
  have hfull : (∫ k in momentumAnnulus s t, w k * oddQuadrupolePositiveTransform g k) =
      ∫ k, w k * oddQuadrupolePositiveTransform g k := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun k hk => by rw [hwSupp k hk, zero_mul]
  rw [hfull, integral_congr_ae ((volume : Measure Space3).ae_ne 0 |>.mono
    (fun k hk => oddQuadrupoleAmplitude_integrand c H I j z hg hs hk)),
    integral_const_mul, integral_conj]
  simp only [pairAmp, mul_assoc, Complex.mul_re, Complex.mul_im, Complex.conj_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]

private theorem hasSum_oddQuadrupole_flux (c : Constants) (H : Harmonics) (I : Band)
    (j : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range)
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) :
    HasSum (fun i => ∫ r in Ioi 0, deriv (Canonical.FlatCone.profile c H z U i) r *
        transformShape (oddQuadrupoleProfile j g) i r)
      (c.hbar * (pairAmp z (oddQuadrupoleAmplitude c H I j g)).im) := by
  classical
  rw [← (oddQuadrupoleAmplitude_modeFlux c H I j hg hs hz hU).2]
  have h0 : tensorT (0 : ℝ → ℝ) = 0 := by funext r; simp [tensorT]
  have hNot : (oddQuadrupoleMode j).type ≠ .scalar := by change Species.odd ≠ Species.scalar; decide
  simpa only [transformShape, oddQuadrupoleProfile, ite_true,
    hNot, ite_false] using
    (hasSum_single (oddQuadrupoleMode j) (f := fun i => ∫ r in Ioi 0,
      deriv (Canonical.FlatCone.profile c H z U i) r *
        transformShape (oddQuadrupoleProfile j g) i r)
      (fun i hi => by simp [transformShape, oddQuadrupoleProfile, hi, h0]))

/-- The certified inverse has the explicit canonical odd quadrupole column,
with amplitude equality almost everywhere in Lebesgue momentum. -/
theorem oddQuadrupoleAmplitude_inverse_eq {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (j : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    B.test (oddQuadrupoleProfile j g) =ᵐ[volume] oddQuadrupoleAmplitude c H I j g := by
  have hY := smoothList_oddQuadrupoleProfile j hg hs
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  apply amplitude_eq_of_annular_im (B.finite _ hY).1 (oddQuadrupoleAmplitude_amplitude c H I j hg₁ hs)
  intro z hz
  obtain ⟨U, hU, hB⟩ := B.duality z hz
  exact mul_left_cancel₀ c.quantum.ne'
    ((hB _ hY).2.unique (hasSum_oddQuadrupole_flux c H I j hg₁ hs hz hU))

/-- The explicit column belongs to the first-energy amplitude space. -/
theorem oddQuadrupoleAmplitude_finiteEnergy {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (j : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    Amplitude (toEnergy c (oddQuadrupoleAmplitude c H I j g)) := by
  have h := (B.finite _ (smoothList_oddQuadrupoleProfile j hg hs)).2
  have he : toEnergy c (B.test (oddQuadrupoleProfile j g)) =ᵐ[volume]
      toEnergy c (oddQuadrupoleAmplitude c H I j g) := (oddQuadrupoleAmplitude_inverse_eq B j hg hs).mono
    (fun k hk => show toEnergy c (B.test (oddQuadrupoleProfile j g)) k =
      toEnergy c (oddQuadrupoleAmplitude c H I j g) k by simp only [toEnergy, weightedAmp, hk])
  exact ⟨fun a => (h.1 a).ae_eq (he.fun_comp fun v => v a),
    (h.2.and he).mono fun k ⟨hk, heq⟩ => heq ▸ hk⟩

end QG.Scalar.Laboratory
