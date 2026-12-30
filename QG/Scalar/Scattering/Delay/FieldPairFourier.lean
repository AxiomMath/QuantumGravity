import QG.Scalar.Scattering.Delay.RadialDelayMotionFourier
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectOperator
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase
import QG.Scalar.Scattering.Transport.FieldOrbit

/-! Fourier pairing and phase limits for a relative position multiplier. -/

noncomputable section

open Filter FourierTransform Function MeasureTheory Set
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.LogMass

open private positionMotion positionMotion_ae motion_measurePreserving translationPhase
  translationPhase_continuous translationPhase_norm fourier_positionMotion_ae reflectPosition
  from QG.Scalar.Scattering.Delay.RadialDelayMotionFourier
open private lp_norm_sq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectOperator
open private fibrePhase_measurable fibrePhase_norm from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

variable {n : ℕ}

local notation "P" => Position n
local notation "vol" => (volume : Measure P)
local notation "H" => Lp ℂ 2 vol

private theorem pairFourier_reflect_ae (u : H) :
    ⇑(reflectPosition u) =ᵐ[vol] fun z => u (-z) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg vol)

private theorem pairFourier_inverse_reflect (u : H) :
    (𝓕⁻ u : H) = reflectPosition (𝓕 u) := by
  apply (SchwartzMap.denseRange_toLpCLM (E := P) (F := ℂ) (μ := vol)
    (p := 2) ENNReal.ofNat_ne_top).induction_on
      (p := fun v => (𝓕⁻ v : H) = reflectPosition (𝓕 v)) u
  · exact isClosed_eq (Lp.fourierTransformₗᵢ P ℂ).symm.continuous
      (reflectPosition.continuous.comp (Lp.fourierTransformₗᵢ P ℂ).continuous)
  intro f
  change (𝓕⁻ (f.toLp 2 vol) : H) = reflectPosition (𝓕 (f.toLp 2 vol))
  rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕⁻ f).coeFn_toLp 2 vol, pairFourier_reflect_ae ((𝓕 f).toLp 2 vol),
    (Measure.measurePreserving_neg vol).quasiMeasurePreserving.ae ((𝓕 f).coeFn_toLp 2 vol)]
    with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
  exact Real.fourierInv_eq_fourier_neg f z

private def pairFourier_shift (a : P) (u : H) : H :=
  positionMotion (LinearIsometryEquiv.refl ℝ P) a u

private theorem pairFourier_shift_ae (a : P) (u : H) :
    ⇑(pairFourier_shift a u) =ᵐ[vol] fun p => u (p - a) :=
  positionMotion_ae (LinearIsometryEquiv.refl ℝ P) a u

private theorem pairFourier_shift_preserving (a : P) :
    MeasurePreserving (fun p : P => p - a) vol vol :=
  motion_measurePreserving (LinearIsometryEquiv.refl ℝ P) a

private theorem pairFourier_shift_inverse (a : P) (u : H) :
    ⇑(𝓕⁻ (pairFourier_shift a u) : H) =ᵐ[vol]
      fun z => translationPhase a (-z) * (𝓕⁻ u : H) z := by
  rw [pairFourier_inverse_reflect (pairFourier_shift a u), pairFourier_inverse_reflect u]
  filter_upwards [pairFourier_reflect_ae (𝓕 (pairFourier_shift a u)),
    pairFourier_reflect_ae (𝓕 u),
    (Measure.measurePreserving_neg vol).quasiMeasurePreserving.ae
      (fourier_positionMotion_ae (LinearIsometryEquiv.refl ℝ P) a u)] with z h₁ h₂ h₃
  change (𝓕 (pairFourier_shift a u) : H) (-z) = translationPhase a (-z) * (𝓕 u : H) (-z) at h₃
  rw [h₁, h₂]
  exact h₃

private def pairFourier_density (g : Bump) : 𝓢(Space3, ℂ) :=
  𝓕 (g.g.postcompCLM Complex.ofRealCLM)

private theorem pairFourier_inversion (g : Bump) (S : Space3 → P) (L : P → Space3)
    (had : ∀ r z, ⟪S r,z⟫_ℝ = ⟪r,L z⟫_ℝ) (z : P) :
    (g.g (L z) : ℂ) = ∫ r, pairFourier_density g r * translationPhase (S r) (-z) := by
  calc
    _ = (𝓕⁻ (pairFourier_density g)) (L z) := by
      rw [pairFourier_density, fourierInv_fourier_eq]
      rfl
    _ = _ := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by
        simp only [translationPhase, inner_neg_right, had r z, smul_eq_mul]
        rw [mul_comm (pairFourier_density g r)]
        congr 2
        push_cast
        ring

private theorem pairFourier_integrable (g : Bump)
    {m : Space3 × P → P} (hm : Measurable m)
    (hmp : ∀ r, MeasurePreserving (fun p => m (r, p)) vol vol)
    {a : Space3 × P → ℂ} (ha : Measurable a)
    (ha' : ∀ q, ‖a q‖ ≤ ‖pairFourier_density g q.1‖)
    {w u : P → ℂ} (hwm : Measurable w) (hum : Measurable u)
    (hw : MemLp w 2 vol) (hu : MemLp u 2 vol) :
    Integrable (fun q => a q * (conj (w q.2) * u (m q)))
      ((volume : Measure Space3).prod vol) := by
  let D (q : Space3 × P) := ‖pairFourier_density g q.1‖ * (‖w q.2‖ * ‖u (m q)‖)
  let C := Real.sqrt (∫ p, ‖w p‖ ^ 2) * Real.sqrt (∫ p, ‖u p‖ ^ 2)
  have hD : Measurable D := ((pairFourier_density g).continuous.measurable.comp
    measurable_fst).norm.mul ((hwm.comp measurable_snd).norm.mul (hum.comp hm).norm)
  have hrow (r : Space3) : Integrable (fun p => ‖w p‖ * ‖u (m (r, p))‖) vol :=
    hw.norm.integrable_mul ((hu.comp_measurePreserving (hmp r)).norm)
  have hbound (r : Space3) : (∫ p, ‖w p‖ * ‖u (m (r, p))‖) ≤ C := by
    have he : (∫ p, ‖u (m (r, p))‖ ^ 2) = ∫ p, ‖u p‖ ^ 2 := by
      calc
        _ = ∫ p, ‖u p‖ ^ 2 ∂Measure.map (fun p => m (r, p)) vol :=
          (integral_map (hmp r).measurable.aemeasurable
            (hum.norm.pow_const 2).aestronglyMeasurable).symm
        _ = _ := by rw [(hmp r).map_eq]
    have hi := integral_mul_le_sqrt_integral_sq_mul hw.norm
      (hu.comp_measurePreserving (hmp r)).norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    simpa only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), he, C] using hi
  have hDi : Integrable D ((volume : Measure Space3).prod vol) := by
    refine (integrable_prod_iff hD.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun r => (hrow r).const_mul ‖pairFourier_density g r‖
    · apply (((pairFourier_density g).integrable.norm).mul_const C).mono'
        hD.aestronglyMeasurable.norm.integral_prod_right'
      exact Eventually.of_forall fun r => by
        simp only [D, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))), integral_const_mul]
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact mul_le_mul_of_nonneg_left (hbound r) (norm_nonneg _)
  have hF := ha.mul ((Complex.continuous_conj.measurable.comp (hwm.comp measurable_snd)).mul
    (hum.comp hm))
  apply hDi.mono' hF.aestronglyMeasurable
  exact Eventually.of_forall fun q => by
    change ‖a q * (conj (w q.2) * u (m q))‖ ≤ D q
    simp only [D, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (ha' q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem pairFourier_pairing (g : Bump) (S : Space3 → P) (hS : Measurable S)
    (L : P → Space3) (had : ∀ r z, ⟪S r,z⟫_ℝ = ⟪r,L z⟫_ℝ)
    (B : H →L[ℂ] H) (hB : ∀ u, ⇑(B u) =ᵐ[vol] fun z => (g.g (L z) : ℂ) * u z)
    (w u : H) {W U : P → ℂ} (hWm : Measurable W) (hUm : Measurable U)
    (hW : ⇑w =ᵐ[vol] W) (hU : ⇑u =ᵐ[vol] U) :
    ⟪(𝓕⁻ w : H), B (𝓕⁻ u)⟫_ℂ =
      ∫ p, ∫ r, pairFourier_density g r * (conj (W p) * U (p - S r)) := by
  let Iw : H := 𝓕⁻ w
  let Iu : H := 𝓕⁻ u
  let hw := Lp.aestronglyMeasurable Iw
  let hu := Lp.aestronglyMeasurable Iu
  let f := hw.mk Iw
  let k := hu.mk Iu
  let a := pairFourier_density g
  let J (q : Space3 × P) := a q.1 * translationPhase (S q.1) (-q.2) * (conj (f q.2) * k q.2)
  let Q (q : Space3 × P) := a q.1 * (conj (W q.2) * U (q.2 - S q.1))
  have ha : Measurable (fun q : Space3 × P => a q.1) := a.continuous.measurable.comp measurable_fst
  have hm : Measurable (fun q : Space3 × P => translationPhase (S q.1) (-q.2)) := by
    unfold translationPhase
    have hr := hS.comp (measurable_fst : Measurable (Prod.fst : Space3 × P → Space3))
    fun_prop
  have hJ : Integrable J ((volume : Measure Space3).prod vol) :=
    pairFourier_integrable g (m := Prod.snd) measurable_snd (fun _ => MeasurePreserving.id vol)
      (ha.mul hm) (fun q => by
        change ‖a q.1 * translationPhase (S q.1) (-q.2)‖ ≤ ‖a q.1‖
        simp only [norm_mul, translationPhase_norm, mul_one, le_refl])
      hw.stronglyMeasurable_mk.measurable hu.stronglyMeasurable_mk.measurable
      ((memLp_congr_ae hw.ae_eq_mk).mp (Lp.memLp Iw))
      ((memLp_congr_ae hu.ae_eq_mk).mp (Lp.memLp Iu))
  have hQ : Integrable Q ((volume : Measure Space3).prod vol) :=
    pairFourier_integrable g (measurable_snd.sub (hS.comp measurable_fst))
      (fun r => pairFourier_shift_preserving (S r)) ha (fun _ => le_rfl)
      hWm hUm ((memLp_congr_ae hW).mp (Lp.memLp w)) ((memLp_congr_ae hU).mp (Lp.memLp u))
  calc
    _ = ∫ z, ∫ r, J (r, z) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hB Iu, hw.ae_eq_mk, hu.ae_eq_mk] with z hb hf hk
      rw [RCLike.inner_apply', hb, hf, hk, pairFourier_inversion g S L had,
        ← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by unfold J a; ring
    _ = ∫ r, ∫ z, J (r, z) := (integral_integral_swap hJ).symm
    _ = ∫ r, ∫ p, Q (r, p) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by
        have hpos : (∫ z, J (r, z)) = a r * ⟪Iw, (𝓕⁻ (pairFourier_shift (S r) u) : H)⟫_ℂ := by
          rw [L2.inner_def, ← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [hw.ae_eq_mk, hu.ae_eq_mk, pairFourier_shift_inverse (S r) u]
            with z hf hk hshift
          rw [RCLike.inner_apply', hf, hshift, hk]
          unfold J
          ring
        have hspec : (∫ p, Q (r, p)) = a r * ⟪w, pairFourier_shift (S r) u⟫_ℂ := by
          rw [L2.inner_def, ← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [hW, pairFourier_shift_ae (S r) u,
            (pairFourier_shift_preserving (S r)).quasiMeasurePreserving.ae hU] with p hw' hs hu'
          rw [RCLike.inner_apply', hw', hs, hu']
        change (∫ z, J (r, z)) = ∫ p, Q (r, p)
        rw [hpos, hspec]
        exact congrArg (a r * ·) ((Lp.fourierTransformₗᵢ P ℂ).symm.inner_map_map _ _)
    _ = _ := integral_integral_swap hQ

private theorem pairFourier_positive (g : Bump) (L : P → Space3) (hL : Measurable L)
    (B : H →L[ℂ] H) (hB : ∀ u, ⇑(B u) =ᵐ[vol] fun z => (g.g (L z) : ℂ) * u z)
    (f : H) : ‖B f‖ ^ 2 ≤ Complex.re ⟪f, B f⟫_ℂ := by
  let b (z : P) := g.g (L z)
  have hb (z : P) : 0 ≤ b z ∧ b z ≤ 1 := g.bounds (L z)
  have hm : Measurable b := g.g.continuous.measurable.comp hL
  have hi : Integrable (fun z => ‖f z‖ ^ 2) vol := (Lp.memLp f).integrable_norm_pow (by norm_num)
  have hbi : Integrable (fun z => b z * ‖f z‖ ^ 2) vol := by
    exact hi.bdd_mul (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hb z).1]
      exact (hb z).2)
  have hval : Complex.re ⟪f, B f⟫_ℂ = ∫ z, b z * ‖f z‖ ^ 2 := by
    have hh := L2.integrable_inner (𝕜 := ℂ) f (B f)
    rw [L2.inner_def]
    change RCLike.re (∫ z, ⟪f z, (B f) z⟫_ℂ) = _
    rw [← integral_re hh]
    apply integral_congr_ae
    filter_upwards [hB f] with z hz
    rw [RCLike.inner_apply', hz]
    change (conj (f z) * ((b z : ℂ) * f z)).re = b z * ‖f z‖ ^ 2
    rw [mul_left_comm (conj (f z)), Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [lp_norm_sq, hval]
  apply integral_mono_ae ((Lp.memLp (B f)).integrable_norm_pow (by norm_num)) hbi
  filter_upwards [hB f] with z hz
  rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb z).1, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hb z).2 (hb z).1)
    (sq_nonneg _)

private theorem pairFourier_commute (g : Bump) (S : Space3 → P) (hS : Measurable S)
    (L : P → Space3) (had : ∀ r z, ⟪S r,z⟫_ℝ = ⟪r,L z⟫_ℝ)
    (B : H →L[ℂ] H) (hB : ∀ u, ⇑(B u) =ᵐ[vol] fun z => (g.g (L z) : ℂ) * u z)
    {E : P → ℝ} (hE : Measurable E) (hinv : ∀ p r, E (p - S r) = E p) (s : ℝ) (u : H) :
    let V := trialPhaseIsometry vol (hE.const_mul (-s))
    B (𝓕⁻ (V u)) = 𝓕⁻ (V (𝓕 (B (𝓕⁻ u)))) := by
  let V := trialPhaseIsometry vol (hE.const_mul (-s))
  let F := Lp.fourierTransformₗᵢ P ℂ
  let v := F (B (F.symm u))
  change B (F.symm (V u)) = F.symm (V v)
  have hpair (w : H) :
      ⟪F.symm (V w), B (F.symm (V u))⟫_ℂ = ⟪F.symm w, B (F.symm u)⟫_ℂ := by
    let hw := Lp.aestronglyMeasurable w
    let hu := Lp.aestronglyMeasurable u
    let a := hw.mk w
    let b := hu.mk u
    let T (p : P) := cis (-s * E p)
    have ha : Measurable a := hw.stronglyMeasurable_mk.measurable
    have hb : Measurable b := hu.stronglyMeasurable_mk.measurable
    have hT : Measurable T := fibrePhase_measurable (hE.const_mul (-s))
    have hWa : ⇑(V w) =ᵐ[vol] fun p => T p * a p := by
      filter_upwards [trialPhaseIsometry_ae vol (hE.const_mul (-s)) w, hw.ae_eq_mk]
        with p hp hw'
      exact hp.trans (congrArg (T p * ·) hw')
    have hUb : ⇑(V u) =ᵐ[vol] fun p => T p * b p := by
      filter_upwards [trialPhaseIsometry_ae vol (hE.const_mul (-s)) u, hu.ae_eq_mk]
        with p hp hu'
      exact hp.trans (congrArg (T p * ·) hu')
    change ⟪(𝓕⁻ (V w) : H), B (𝓕⁻ (V u))⟫_ℂ = ⟪(𝓕⁻ w : H), B (𝓕⁻ u)⟫_ℂ
    rw [pairFourier_pairing g S hS L had B hB (V w) (V u) (hT.mul ha) (hT.mul hb) hWa hUb,
      pairFourier_pairing g S hS L had B hB w u ha hb hw.ae_eq_mk hu.ae_eq_mk]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => integral_congr_ae (Eventually.of_forall fun r => by
      have he : T (p - S r) = T p := by simp only [T, hinv]
      have hn : conj (T p) * T p = 1 := by
        have hnorm : ‖T p‖ = 1 := fibrePhase_norm _
        rw [Complex.conj_mul', hnorm, Complex.ofReal_one, one_pow]
      simp only [Pi.mul_apply, map_mul, he]
      calc
        pairFourier_density g r * (conj (T p) * conj (a p) * (T p * b (p - S r))) =
            pairFourier_density g r * ((conj (T p) * T p) * (conj (a p) * b (p - S r))) := by
          ring
        _ = _ := by rw [hn, one_mul])
  apply (ext_iff_inner_left ℂ).mpr
  intro k
  let w := V.symm (F k)
  have hkw : F.symm (V w) = k := by simp [w]
  rw [← hkw, hpair w]
  exact (F.symm.inner_map_eq_flip w (B (F.symm u))).trans
    ((F.symm.inner_map_map (V w) (V v)).trans (V.inner_map_map w v)).symm

private theorem pairFourier_decay (g : Bump) (S : Space3 → P) (hS : Measurable S)
    (L : P → Space3) (hL : Measurable L) (had : ∀ r z, ⟪S r,z⟫_ℝ = ⟪r,L z⟫_ℝ)
    (B : H →L[ℂ] H) (hB : ∀ u, ⇑(B u) =ᵐ[vol] fun z => (g.g (L z) : ℂ) * u z)
    {E : P → ℝ} (hE : Measurable E)
    (hac : ∀ᵐ p ∂vol, (volume : Measure Space3).map (fun r => E (p - S r)) ≪
      (volume : Measure ℝ)) (u : H) :
    Tendsto (fun s : ℝ => B (𝓕⁻ (trialPhaseIsometry vol (hE.const_mul (-s)) u)))
      (cocompact ℝ) (𝓝 0) := by
  let hu := Lp.aestronglyMeasurable u
  let f := hu.mk u
  let V (s : ℝ) := trialPhaseIsometry vol (hE.const_mul (-s))
  let U (s : ℝ) (p : P) := cis (-s * E p) * f p
  let a := pairFourier_density g
  let J (q : Space3 × P) := a q.1 * (conj (f q.2) * f (q.2 - S q.1))
  let R (s : ℝ) (q : P × Space3) := a q.2 * (conj (U s q.1) * U s (q.1 - S q.2))
  have hfm : Measurable f := hu.stronglyMeasurable_mk.measurable
  have hfi : MemLp f 2 vol := (memLp_congr_ae hu.ae_eq_mk).mp (Lp.memLp u)
  have hUm (s : ℝ) : Measurable (U s) := (fibrePhase_measurable (hE.const_mul (-s))).mul hfm
  have hU (s : ℝ) : ⇑(V s u) =ᵐ[vol] U s := by
    filter_upwards [trialPhaseIsometry_ae vol (hE.const_mul (-s)) u, hu.ae_eq_mk]
      with p hp hfp
    exact hp.trans (congrArg (cis (-s * E p) * ·) hfp)
  have hJ : Integrable J ((volume : Measure Space3).prod vol) :=
    pairFourier_integrable g (measurable_snd.sub (hS.comp measurable_fst))
      (fun r => pairFourier_shift_preserving (S r)) (a.continuous.measurable.comp measurable_fst)
      (fun _ => le_rfl) hfm hfm hfi hfi
  have hRm (s : ℝ) : Measurable (R s) :=
    (a.continuous.measurable.comp measurable_snd).mul
      ((Complex.continuous_conj.measurable.comp ((hUm s).comp measurable_fst)).mul
        ((hUm s).comp (measurable_fst.sub (hS.comp measurable_snd))))
  have hfactor (s : ℝ) (p : P) (r : Space3) :
      R s (p, r) = conj (cis (-s * E p)) * (J (r, p) * cis (-(s * E (p - S r)))) := by
    simp only [R, U, J, map_mul, neg_mul]
    ring
  have hfactInt (s : ℝ) (p : P) :
      (∫ r, R s (p, r)) =
        conj (cis (-s * E p)) * ∫ r, J (r, p) * cis (-(s * E (p - S r))) := by
    simp_rw [hfactor s p]
    exact integral_const_mul _ _
  have hpoint : ∀ᵐ p ∂vol,
      Tendsto (fun s : ℝ => ∫ r, R s (p, r)) (cocompact ℝ) (𝓝 0) := by
    filter_upwards [hJ.swap.prod_right_ae, hac] with p hp hpc
    have hm : Measurable (fun r => E (p - S r)) := hE.comp (measurable_const.sub hS)
    have hf := fieldOrbit_tendsto_of_ac hm hpc (fun r => J (r, p)) hp
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    simpa only [hfactInt, norm_mul, Complex.norm_conj, fibrePhase_norm, one_mul, norm_zero]
      using hf.norm
  have hbound (s : ℝ) (p : P) : ‖∫ r, R s (p, r)‖ ≤ ∫ r, ‖J (r, p)‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [hfactor, norm_mul, Complex.norm_conj, fibrePhase_norm, one_mul, mul_one]
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hlim : Tendsto (fun s : ℝ => ∫ p, ∫ r, R s (p, r)) (cocompact ℝ) (𝓝 0) := by
    rw [← show (∫ _ : P, (0 : ℂ)) = 0 from integral_zero _ _]
    exact tendsto_integral_filter_of_dominated_convergence (fun p => ∫ r, ‖J (r, p)‖)
      (Eventually.of_forall fun s => (hRm s).aestronglyMeasurable.integral_prod_right')
      (Eventually.of_forall fun s => Eventually.of_forall (hbound s))
      hJ.swap.norm.integral_prod_left hpoint
  let fpos (s : ℝ) : H := 𝓕⁻ (V s u)
  have hpair : Tendsto (fun s => ⟪fpos s, B (fpos s)⟫_ℂ) (cocompact ℝ) (𝓝 0) :=
    hlim.congr fun s =>
      (pairFourier_pairing g S hS L had B hB (V s u) (V s u) (hUm s) (hUm s) (hU s) (hU s)).symm
  have hreal : Tendsto (fun s => Complex.re ⟪fpos s, B (fpos s)⟫_ℂ)
      (cocompact ℝ) (𝓝 0) := by
    have ht := (Complex.continuous_re.tendsto 0).comp hpair
    rw [Complex.zero_re] at ht
    exact ht
  have hsq : Tendsto (fun s => ‖B (fpos s)‖ ^ 2) (cocompact ℝ) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
      (fun _ => sq_nonneg _) (fun s => pairFourier_positive g L hL B hB (fpos s))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun s => Real.sqrt_sq (norm_nonneg (B (fpos s)))

/-- A relative Schwartz multiplier preserves a shift-invariant phase
exactly, and vanishes strongly on phases with absolutely continuous
translated laws. -/
theorem fieldPairFourier (c : Constants) (g : Bump) {n : ℕ}
    (S : Space3 → Position n) (hS : Measurable S)
    (L : Position n → Space3) (hL : Measurable L)
    (had : ∀ r z, ⟪S r,z⟫_ℝ = ⟪r,L z⟫_ℝ)
    (B : Lp ℂ 2 (volume : Measure (Position n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Position n)))
    (hB : ∀ u, ⇑(B u) =ᵐ[volume] fun z => (g.g (L z) : ℂ) * u z)
    {E : Position n → ℝ} (hE : Measurable E)
    (h : (∀ p r, E (p - S r) = E p) ∨
      ∀ᵐ p ∂(volume : Measure (Position n)), (volume : Measure Space3).map (fun r => E (p - S r)) ≪ (volume : Measure ℝ))
    (u : Lp ℂ 2 (volume : Measure (Position n))) :
    let U (t : ℝ) := trialPhaseIsometry (volume : Measure (Position n)) (hE.const_mul (-(t / c.hbar)))
    ∃ v : Lp ℂ 2 (volume : Measure (Position n)), Tendsto (fun t => B (𝓕⁻ (U t u)) - 𝓕⁻ (U t v)) (cocompact ℝ) (𝓝 0) := by
  let U (t : ℝ) := trialPhaseIsometry (volume : Measure (Position n)) (hE.const_mul (-(t / c.hbar)))
  rcases h with hinv | hac
  · let v : Lp ℂ 2 (volume : Measure (Position n)) := 𝓕 (B (𝓕⁻ u))
    refine ⟨v, ?_⟩
    have hz (t : ℝ) : B (𝓕⁻ (U t u)) - 𝓕⁻ (U t v) = 0 :=
      sub_eq_zero.mpr (pairFourier_commute g S hS L had B hB hE hinv (t / c.hbar) u)
    exact tendsto_const_nhds.congr fun t => (hz t).symm
  · refine ⟨0, ?_⟩
    have htime : Tendsto (fun t : ℝ => t / c.hbar) (cocompact ℝ) (cocompact ℝ) := by
      nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
      rw [← comap_norm_atTop, tendsto_comap_iff]
      change Tendsto (fun t : ℝ => ‖t / c.hbar‖) (cocompact ℝ) atTop
      simp only [norm_div, Real.norm_of_nonneg c.quantum.le]
      exact tendsto_norm_cocompact_atTop.atTop_div_const c.quantum
    have hd := (pairFourier_decay g S hS L hL had B hB hE hac u).comp htime
    change Tendsto (fun t : ℝ => B (𝓕⁻ (U t u))) (cocompact ℝ) (𝓝 0) at hd
    change Tendsto (fun t : ℝ => B (𝓕⁻ (U t u)) - 𝓕⁻ (U t 0)) (cocompact ℝ) (𝓝 0)
    simp only [map_zero, fourierInv_zero, sub_zero]
    exact hd

end QG.Scalar.Scattering
