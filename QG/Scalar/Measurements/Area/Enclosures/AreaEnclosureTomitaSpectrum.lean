import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalWhite
import QG.Scalar.Fields.Operators.ClosedFormSpectrum
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-! The spectral resolution of the closed Tomita form of the actual
Gaussian enlargement. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Recognition QG.Spectral
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

private theorem anti_inner {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (K : Y ≃ₛₗᵢ[starRingEnd ℂ] Y) (u v : Y) :
    ⟪K u, K v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (K u) (K v),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) u v]
  have hadd : ‖K u + K v‖ = ‖u + v‖ := by rw [← map_add, K.norm_map]
  have hsub : ‖K u - K v‖ = ‖u - v‖ := by rw [← map_sub, K.norm_map]
  have hplus : ‖K u + Complex.I • K v‖ = ‖u - Complex.I • v‖ := by
    rw [← K.norm_map (u - Complex.I • v), map_sub, map_smulₛₗ,
      Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hminus : ‖K u - Complex.I • K v‖ = ‖u + Complex.I • v‖ := by
    rw [← K.norm_map (u + Complex.I • v), map_add, map_smulₛₗ,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  simp only [RCLike.I_to_complex, hadd, hsub, hplus, hminus, map_div₀, map_add,
    map_sub, map_mul, map_pow, RCLike.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

variable {Y : Hilbert}

private theorem tomitaGraph_add {K : Submodule ℝ Y.E} {u v a b : Y.E}
    (hu : (u,a) ∈ tomitaGraph K) (hv : (v,b) ∈ tomitaGraph K) :
    (u+v,a+b) ∈ tomitaGraph K := by
  obtain ⟨f,hf,g,hg,rfl,rfl⟩ := hu
  obtain ⟨f',hf',g',hg',rfl,rfl⟩ := hv
  exact ⟨f+f', K.add_mem hf hf', g+g', K.add_mem hg hg',
    by rw [smul_add]; abel, by rw [smul_add]; abel⟩

private theorem complex_smul_tomitaGraph {K : Submodule ℝ Y.E} {u a : Y.E}
    (h : (u,a) ∈ tomitaGraph K) (z : ℂ) :
    (z • u, conj z • a) ∈ tomitaGraph K := by
  obtain ⟨f,hf,g,hg,rfl,rfl⟩ := h
  refine ⟨z.re • f-z.im • g, K.sub_mem (K.smul_mem _ hf) (K.smul_mem _ hg),
    z.im • f+z.re • g, K.add_mem (K.smul_mem _ hf) (K.smul_mem _ hg), ?_, ?_⟩
  · simp only [← Complex.coe_smul, smul_add, smul_smul]
    have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    have hzi : z * Complex.I = -(z.im : ℂ) + Complex.I * (z.re : ℂ) := calc
      z * Complex.I = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * Complex.I :=
        congrArg (· * Complex.I) hz.symm
      _ = _ := by linear_combination (z.im : ℂ) * Complex.I_sq
    have hzf : z • f = (z.re : ℂ) • f + (Complex.I * (z.im : ℂ)) • f := by
      rw [← add_smul, mul_comm Complex.I, hz]
    rw [hzi, hzf, sub_eq_add_neg, add_smul, neg_smul]
    abel
  · simp only [← Complex.coe_smul, smul_sub, smul_add, smul_smul]
    have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    have hc : conj z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := calc
      conj z = conj ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := congrArg _ hz.symm
      _ = _ := by simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, sub_eq_add_neg]
    have hci : conj z * Complex.I = (z.im : ℂ) + Complex.I * (z.re : ℂ) := by
      rw [hc]
      linear_combination -(z.im : ℂ) * Complex.I_sq
    rw [hci, hc, sub_smul, add_smul]
    simp only [mul_comm (z.im : ℂ) Complex.I]
    abel

private def linearizedTomita (K : Submodule ℝ Y.E) (hK : IsClosed (K : Set Y.E))
    (J : Y.E ≃ₛₗᵢ[starRingEnd ℂ] Y.E) :
    ClosedSubmodule ℂ (WithLp 2 (Y.E × Y.E)) := by
  let V : Submodule ℂ (WithLp 2 (Y.E × Y.E)) :=
    { carrier := {p | (p.ofLp.1,J.symm p.ofLp.2) ∈ tomitaGraph K}
      zero_mem' := by
        change ((0 : Y.E),J.symm 0) ∈ tomitaGraph K
        exact ⟨0,K.zero_mem,0,K.zero_mem,by simp,by simp⟩
      add_mem' := by
        intro p q hp hq
        change (p.ofLp.1+q.ofLp.1,J.symm (p.ofLp.2+q.ofLp.2)) ∈ tomitaGraph K
        rw [map_add]
        exact tomitaGraph_add hp hq
      smul_mem' := by
        intro z p hp
        change (z • p.ofLp.1,J.symm (z • p.ofLp.2)) ∈ tomitaGraph K
        rw [map_smulₛₗ]
        exact complex_smul_tomitaGraph hp z }
  refine ⟨V, (tomitaGraph_closed hK).preimage ?_⟩
  change Continuous (fun p : WithLp 2 (Y.E × Y.E) => (p.ofLp.1,J.symm p.ofLp.2))
  exact (WithLp.continuous_fst 2 Y.E Y.E).prodMk
    (J.symm.continuous.comp (WithLp.continuous_snd 2 Y.E Y.E))

private def tomitaInclusion (K : Submodule ℝ Y.E) (hK : IsClosed (K : Set Y.E))
    (J : Y.E ≃ₛₗᵢ[starRingEnd ℂ] Y.E) : linearizedTomita K hK J →L[ℂ] Y.E :=
  (WithLp.fstL 2 ℂ Y.E Y.E).comp (linearizedTomita K hK J).toSubmodule.subtypeL

/-- A closed separated real space with dense complex domain has the
spectral resolution of its exact `S* S` graph, with no zero spectral mass.
The auxiliary conjugate-linear isometry only gives complex coordinates
to the graph norm. -/
theorem tomita_positiveSpectrum (K : Submodule ℝ Y.E) (hK : IsClosed (K : Set Y.E))
    (hSep : Separated K) (hDense : Dense (Prod.fst '' tomitaGraph K))
    (J : Y.E ≃ₛₗᵢ[starRingEnd ℂ] Y.E) :
    ∃ D : Spectrum Y, D.nonnegative ∧ (∀ v : Y.E, ∀ᵐ u ∂D.law v, 0 < u) ∧
      (∀ v w : Y.E, Graph D.operator v w ↔
        ∃ a, (v,a) ∈ tomitaGraph K ∧
          ∀ y b : Y.E, (y,b) ∈ tomitaGraph K → ⟪a,b⟫_ℂ = ⟪y,w⟫_ℂ) ∧
      (∀ v : Y.E, v ∈ D.root.domain ↔ ∃ a, (v,a) ∈ tomitaGraph K) ∧
      (∀ v a r : Y.E, (v,a) ∈ tomitaGraph K → Graph D.root v r → ‖r‖ = ‖a‖) := by
  let _ : CompleteSpace Y.E := Y.complete
  let V := linearizedTomita K hK J
  let I := tomitaInclusion K hK J
  let lift (v a : Y.E) (ha : (v,a) ∈ tomitaGraph K) : V :=
    ⟨WithLp.toLp 2 (v,J a), by
      change (v,J.symm (J a)) ∈ tomitaGraph K
      rwa [J.symm_apply_apply]⟩
  have hGraph (p : V) : (I p,J.symm p.val.ofLp.2) ∈ tomitaGraph K := p.property
  have hLift (p : V) : lift (I p) (J.symm p.val.ofLp.2) (hGraph p) = p := by
    apply Subtype.ext
    apply (WithLp.linearEquiv 2 ℂ (Y.E × Y.E)).injective
    exact Prod.ext rfl (J.apply_symm_apply _)
  have hI : Function.Injective I := by
    intro p q hp
    have ha := tomitaGraph_single_valued hSep (hGraph p) (by rw [hp]; exact hGraph q)
    apply Subtype.ext
    apply (WithLp.linearEquiv 2 ℂ (Y.E × Y.E)).injective
    exact Prod.ext hp (J.symm.injective ha)
  have hId : DenseRange I := by
    apply hDense.mono
    rintro _ ⟨⟨v,a⟩,ha,rfl⟩
    exact ⟨lift v a ha,rfl⟩
  have hInner (y b v a : Y.E) (hb : (y,b) ∈ tomitaGraph K) (ha : (v,a) ∈ tomitaGraph K) :
      ⟪lift y b hb,lift v a ha⟫_ℂ = ⟪y,v⟫_ℂ + ⟪a,b⟫_ℂ := by
    change ⟪WithLp.toLp 2 (y,J b),WithLp.toLp 2 (v,J a)⟫_ℂ = _
    rw [WithLp.prod_inner_apply]
    change ⟪y,v⟫_ℂ + ⟪J b,J a⟫_ℂ = _
    rw [anti_inner, inner_conj_symm]
  obtain ⟨S, hS, hSpos, hSdom, hSform, _⟩ :=
    QG.Scalar.Fields.closedFormSpectrum hI hId
  let D := addSpectrum S (-1)
  have hExact (v w : Y.E) : Graph D.operator v w ↔
      ∃ a, (v,a) ∈ tomitaGraph K ∧
        ∀ y b : Y.E, (y,b) ∈ tomitaGraph K → ⟪a,b⟫_ℂ = ⟪y,w⟫_ℂ := by
    rw [show Graph D.operator v w ↔ Graph S.operator v (w+v) by
      simpa only [neg_smul, one_smul, add_neg_cancel_right] using
        addSpectrumGraph S (-1) v (w+v)]
    rw [hS, formOperator_graph I hId]
    constructor
    · rintro ⟨p,rfl,hp⟩
      let a := J.symm p.val.ofLp.2
      refine ⟨a,hGraph p,?_⟩
      intro y b hb
      have hGram := hInner y b (I p) a hb (hGraph p)
      rw [hLift p] at hGram
      have h := hGram.symm.trans (hp (lift y b hb))
      change ⟪y,I p⟫_ℂ + ⟪a,b⟫_ℂ = ⟪y,w+I p⟫_ℂ at h
      rw [inner_add_right, add_comm ⟪y,w⟫_ℂ] at h
      exact add_left_cancel h
    · rintro ⟨a,ha,h⟩
      refine ⟨lift v a ha,rfl,fun y => ?_⟩
      have hGram := hInner (I y) (J.symm y.val.ofLp.2) v a (hGraph y) ha
      rw [hLift y] at hGram
      rw [hGram, h _ _ (hGraph y), inner_add_right, add_comm]
  have hD : D.nonnegative := by
    apply (nonnegative_iff D).mpr
    intro v w h
    obtain ⟨a,ha,h⟩ := (hExact v w).mp h
    rw [← h v a ha, inner_self_eq_norm_sq_to_K]
    exact_mod_cast sq_nonneg ‖a‖
  have hLaw (v : Y.E) : D.law v = Measure.map (fun u : ℝ => u + (-1)) (S.law v) := rfl
  have hShiftMeas : Measurable (fun u : ℝ => u + (-1)) := measurable_id.add_const (-1)
  have hDomain (v : Y.E) : v ∈ D.root.domain ↔ v ∈ S.root.domain := by
    let := S.finite v
    rw [rootDom hD, rootDom hSpos, hLaw]
    rw [integrable_map_measure
      (show AEStronglyMeasurable (fun u : ℝ => u) _ from
        measurable_id.aestronglyMeasurable) hShiftMeas.aemeasurable]
    constructor
    · intro h
      have he := h.add (integrable_const (1 : ℝ))
      change Integrable (fun u : ℝ => (u + (-1)) + 1) (S.law v) at he
      simpa only [neg_add_cancel_right] using he
    · intro h
      exact h.add (integrable_const (-1 : ℝ))
  have hDom (v : Y.E) : v ∈ D.root.domain ↔ ∃ a, (v,a) ∈ tomitaGraph K := by
    rw [hDomain, hSdom]
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,hGraph p⟩
    · rintro ⟨a,ha⟩
      exact ⟨lift v a ha,rfl⟩
  have hNorm (v a r : Y.E) (ha : (v,a) ∈ tomitaGraph K) (hr : Graph D.root v r) :
      ‖r‖ = ‖a‖ := by
    let p := lift v a ha
    have hForm := (hSform p p _).mpr rfl
    obtain ⟨u,w,hu,hw,huw⟩ := hForm
    have hu' : Graph S.root v u := hu
    have hEq : ‖u‖^2 = ‖v‖^2 + ‖a‖^2 := by
      rw [show w = u from (graphUnique hu hw).symm] at huw
      rw [hInner v a v a ha ha] at huw
      have h := congrArg Complex.re huw
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) (x := u),
        norm_sq_eq_re_inner (𝕜 := ℂ) (x := v), norm_sq_eq_re_inner (𝕜 := ℂ) (x := a)]
      exact h
    have hEnergy : ‖r‖^2 = ‖u‖^2 - ‖v‖^2 := by
      let := S.finite v
      rw [rootMoment hD hr, hLaw, integral_map hShiftMeas.aemeasurable
        (show AEStronglyMeasurable (fun u : ℝ => u) _ from
          measurable_id.aestronglyMeasurable)]
      change ∫ u, u + (-1) ∂S.law v = _
      rw [integral_add ((rootDom hSpos v).mp hu'.choose) (integrable_const _),
        ← rootMoment hSpos hu', integral_const, lawMass, smul_eq_mul]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  refine ⟨D,hD,fun v => ?_,hExact,hDom,hNorm⟩
  have hz : D.P {0} v = 0 := by
    obtain ⟨a,ha,h⟩ := (hExact (D.P {0} v) 0).mp (groundProject D v)
    have ha0 : a = 0 := inner_self_eq_zero.mp ((h _ a ha).trans (inner_zero_right _))
    subst a
    have hZero : ((0 : Y.E),0) ∈ tomitaGraph K := ⟨0,K.zero_mem,0,K.zero_mem,by simp,by simp⟩
    exact tomitaGraph_single_valued hSep (tomitaGraph_involution ha) hZero
  have hAvoid : ∀ᵐ u ∂D.law v, u ≠ 0 := by
    rw [ae_iff, show {u : ℝ | ¬ u ≠ 0} = {0} by ext u; simp]
    exact (lawZero D (measurableSet_singleton (0 : ℝ)) v).mpr hz
  filter_upwards [positiveAE hD v, hAvoid] with u hu hNe
  exact lt_of_le_of_ne hu (Ne.symm hNe)

set_option maxHeartbeats 1200000 in
/-- The negative logarithm of the actual Gaussian enlargement's modular
operator, with the maximal `exp(-u)` graph on the original screen. -/
theorem physical_enlargement_logitSpectrum {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) :
    let K := screenInterval B t ⊔ screenWhiteBand R
    ∃ KR : Spectrum areaEnclosureScreenHilbert,
      (∀ v w : dialScreen, Graph (KR.mult (fun u => (Real.exp (-u) : ℂ))) v w ↔
        ∃ a, (v,a) ∈ tomitaGraph K ∧
          ∀ y b : dialScreen, (y,b) ∈ tomitaGraph K → ⟪a,b⟫_ℂ = ⟪y,w⟫_ℂ) ∧
      (∀ v : dialScreen, v ∈ (KR.mult (fun u => (Real.exp (-u/2) : ℂ))).domain ↔
        ∃ a, (v,a) ∈ tomitaGraph K) ∧
      (∀ v a r : dialScreen, (v,a) ∈ tomitaGraph K →
        Graph (KR.mult (fun u => (Real.exp (-u/2) : ℂ))) v r → ‖r‖ = ‖a‖) := by
  dsimp only
  obtain ⟨_,hClosed,hSep,_,hDense,_⟩ := physical_enlargement B t R hR
  let E := areaEnclosureChiralScreenEquiv B t
  let J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen :=
    (E.symm.trans (areaAngularLogitModularConj ModeIndex c)).trans E
  obtain ⟨D,_,hPos,hGraph,hDom,hNorm⟩ := tomita_positiveSpectrum (Y := areaEnclosureScreenHilbert)
    (screenInterval B t ⊔ screenWhiteBand R) hClosed hSep hDense J
  let q : ℝ → ℝ := fun u => -Real.log u
  have hq : Measurable q := Real.measurable_log.neg
  let f : ℝ → ℂ := fun u => Real.exp (-u)
  have hf : Measurable f := by unfold f; fun_prop
  let KR := (marginal D hq).spectral
  let g : ℝ → ℂ := fun u => Real.exp (-u/2)
  have hg : Measurable g := by unfold g; fun_prop
  have hHalf (v w : dialScreen) : Graph (KR.mult g) v w ↔ Graph D.root v w := by
    rw [show KR = (marginal D hq).spectral from rfl, marginalGraph D hq hg]
    apply graphCongr D (hg.comp hq) radMeas
    filter_upwards [hPos v] with u hu
    change (Real.exp (-(-Real.log u)/2) : ℂ) = (Real.sqrt u : ℂ)
    rw [neg_neg]
    apply congrArg Complex.ofReal
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hu.le, pow_two, ← Real.exp_add,
      show Real.log u / 2 + Real.log u / 2 = Real.log u by ring, Real.exp_log hu]
  refine ⟨KR, fun v w => ?_, fun v => ?_, fun v a r ha hr => hNorm v a r ha ((hHalf v r).mp hr)⟩
  · change Graph ((marginal D hq).spectral.mult f) v w ↔ _
    rw [marginalGraph D hq hf]
    refine (graphCongr D (hf.comp hq) freqMeas ?_).trans (hGraph v w)
    filter_upwards [hPos v] with u hu
    change (Real.exp (-(-Real.log u)) : ℂ) = (u : ℂ)
    rw [neg_neg, Real.exp_log hu]
  · change v ∈ (KR.mult g).domain ↔ _
    constructor
    · intro hv
      obtain ⟨r,hr⟩ := graphExists.mp hv
      exact (hDom v).mp (graphExists.mpr ⟨r, (hHalf v r).mp hr⟩)
    · intro hv
      obtain ⟨r,hr⟩ := graphExists.mp ((hDom v).mpr hv)
      exact graphExists.mpr ⟨r, (hHalf v r).mpr hr⟩

end QG.Scalar.Laboratory.Enlargement
