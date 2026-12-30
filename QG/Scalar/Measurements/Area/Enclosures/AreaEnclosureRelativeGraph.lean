import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
import QG.Scalar.Fields.Operators.ClosedFormSpectrum
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Relative commutant graphs on the actual enlarged ordinary Fock carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private anti_inner from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum

variable {K : Hilbert} {hbar : ℝ}

/-- The closed relative Tomita graph on pairs of the actual vacuum and
adjoint reads of the physical comparison vector. -/
def relativePairGraph (M : Algebra K) (o v : K.E) : Set (K.E × K.E) :=
  closure ((fun T : Op K => (T o,T.adjoint v)) '' commutant M)

theorem relativePairGraph_pair {M : Algebra K} {o v u a : K.E}
    (h : (u,a) ∈ relativePairGraph M o v) {C : Op K} (hC : C ∈ M) :
    ⟪C o,a⟫_ℂ = ⟪u,C.adjoint v⟫_ℂ := by
  let E : Set (K.E × K.E) := {p | ⟪C o,p.2⟫_ℂ = ⟪p.1,C.adjoint v⟫_ℂ}
  have hE : IsClosed E := isClosed_eq
    (continuous_const.inner continuous_snd) (continuous_fst.inner continuous_const)
  apply closure_minimal _ hE h
  rintro _ ⟨T,hT,rfl⟩
  change ⟪C o,T.adjoint v⟫_ℂ = ⟪T o,C.adjoint v⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    show T (C o) = C (T o) from DFunLike.congr_fun (hT C hC).eq o]

/-- Opposite cyclicity gives closed graph uniqueness for every comparison
vector, including a zero or nonseparating vector. -/
theorem relativePairGraph_unique {M : Algebra K} {o v u a b : K.E}
    (hCyclic : Dense (Submodule.span ℂ ((fun T : Op K => T o) '' M) : Set K.E))
    (ha : (u,a) ∈ relativePairGraph M o v) (hb : (u,b) ∈ relativePairGraph M o v) : a = b := by
  let C := (fun T : Op K => T o) '' M
  let f : K.E →L[ℂ] ℂ := (innerSL ℂ (a-b))
  have hz (y : K.E) (hy : y ∈ C) : f y = 0 := by
    obtain ⟨T,hT,rfl⟩ := hy
    change ⟪a-b,T o⟫_ℂ = 0
    rw [inner_sub_left, sub_eq_zero, ← inner_conj_symm a (T o), ← inner_conj_symm b (T o),
      relativePairGraph_pair ha hT, relativePairGraph_pair hb hT]
  have hDense : Dense (Submodule.span ℂ C : Set K.E) := hCyclic
  have hAll (y : K.E) : f y = 0 := by
    have hSub : Submodule.span ℂ C ≤ f.ker := Submodule.span_le.mpr hz
    have hClosed : IsClosed (f.ker : Set K.E) := f.isClosed_ker
    exact closure_minimal hSub hClosed (hDense y)
  have he : ‖a-b‖ ^ 2 = 0 := by
    have h := hAll (a-b)
    change ⟪a-b,a-b⟫_ℂ = 0 at h
    rw [inner_self_eq_norm_sq_to_K] at h
    apply Complex.ofReal_inj.mp
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, Complex.ofReal_zero] using h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

/-- The exact original relative graph is closed and single-valued on the
Gaussian enlargement. Its first projection is dense since the original
commutant is cyclic on the same vacuum. -/
theorem screenRelativeGraph_closed_dense (F : Fock K hbar) (S : StandardSubspace dialScreen)
    (v : K.E) :
    let M := generated (screenWeylGenerators F S.toClosedSubmodule.toSubmodule)
    let G := relativePairGraph M F.o v
    IsClosed G ∧ Dense (Prod.fst '' G) ∧
      ∀ u a b, (u,a) ∈ G → (u,b) ∈ G → a = b := by
  intro M G
  obtain ⟨⟨hC,_⟩,⟨hC',_⟩⟩ := screenWeyl_cyclic_separating F S
  refine ⟨isClosed_closure, hC'.mono ?_, fun _ _ _ => relativePairGraph_unique hC⟩
  let V : Submodule ℂ K.E :=
    { carrier := (fun T : Op K => T F.o) '' commutant M
      zero_mem' := ⟨0, fun _ _ => Commute.zero_left _, by simp⟩
      add_mem' := by
        rintro a b ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
        exact ⟨A+B,fun T hT => (hA T hT).add_left (hB T hT),rfl⟩
      smul_mem' := by
        rintro z a ⟨A,hA,rfl⟩
        refine ⟨z • A,?_,rfl⟩
        intro T hT
        show (z • A) * T = T * (z • A)
        rw [smul_mul_assoc, mul_smul_comm, (hA T hT).eq] }
  have hSub : Submodule.span ℂ ((fun T : Op K => T F.o) '' commutant M) ≤ V :=
    Submodule.span_le.mpr (fun _ h => h)
  intro t ht
  obtain ⟨A,hA,rfl⟩ := hSub ht
  exact ⟨(A F.o,A.adjoint v), subset_closure ⟨A,hA,rfl⟩, rfl⟩

private theorem relativePairGraph_zero (M : Algebra K) (o v : K.E) :
    (0,0) ∈ relativePairGraph M o v := by
  exact subset_closure ⟨0,fun _ _ => Commute.zero_left _,by simp⟩

private theorem relativePairGraph_add {M : Algebra K} {o v : K.E} {p q : K.E × K.E}
    (hp : p ∈ relativePairGraph M o v) (hq : q ∈ relativePairGraph M o v) :
    p + q ∈ relativePairGraph M o v := by
  let C := (fun T : Op K => (T o,T.adjoint v)) '' commutant M
  have hc : MapsTo (fun x : (K.E × K.E) × (K.E × K.E) => x.1 + x.2) (C ×ˢ C) C := by
    rintro ⟨_,_⟩ ⟨⟨A,hA,rfl⟩,⟨B,hB,rfl⟩⟩
    refine ⟨A+B,fun T hT => (hA T hT).add_left (hB T hT), ?_⟩
    change ((A+B) o,(star (A+B)) v) = (A o + B o,(star A) v + (star B) v)
    rw [star_add]
    rfl
  exact (hc.closure (continuous_fst.add continuous_snd)) (x := (p,q)) (by
    rw [closure_prod_eq]
    exact ⟨hp,hq⟩)

private theorem relativePairGraph_smul {M : Algebra K} {o v x a : K.E} (z : ℂ)
    (h : (x,a) ∈ relativePairGraph M o v) : (z • x,conj z • a) ∈ relativePairGraph M o v := by
  apply closure_minimal _ (isClosed_closure.preimage ((continuous_fst.const_smul z).prodMk
    (continuous_snd.const_smul (conj z)))) h
  rintro _ ⟨A,hA,rfl⟩
  apply subset_closure
  refine ⟨z • A,?_,?_⟩
  · intro T hT
    show (z • A) * T = T * (z • A)
    rw [smul_mul_assoc, mul_smul_comm, (hA T hT).eq]
  · change ((z • A) o,(star (z • A)) v) = (z • A o,conj z • (star A) v)
    rw [star_smul]
    rfl

private def linearizedRelative (M : Algebra K) (o v : K.E)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) : ClosedSubmodule ℂ (WithLp 2 (K.E × K.E)) := by
  let V : Submodule ℂ (WithLp 2 (K.E × K.E)) :=
    { carrier := {p | (p.ofLp.1,J.symm p.ofLp.2) ∈ relativePairGraph M o v}
      zero_mem' := by
        change ((0 : K.E),J.symm 0) ∈ relativePairGraph M o v
        rw [map_zero]
        exact relativePairGraph_zero M o v
      add_mem' := by
        intro p q hp hq
        change (p.ofLp.1+q.ofLp.1,J.symm (p.ofLp.2+q.ofLp.2)) ∈ relativePairGraph M o v
        rw [map_add]
        exact relativePairGraph_add hp hq
      smul_mem' := by
        intro z p hp
        change (z • p.ofLp.1,J.symm (z • p.ofLp.2)) ∈ relativePairGraph M o v
        rw [map_smulₛₗ]
        exact relativePairGraph_smul z hp }
  refine ⟨V, isClosed_closure.preimage ?_⟩
  exact (WithLp.continuous_fst 2 K.E K.E).prodMk
    (J.symm.continuous.comp (WithLp.continuous_snd 2 K.E K.E))

private def relativeInclusion (M : Algebra K) (o v : K.E)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) : linearizedRelative M o v J →L[ℂ] K.E :=
  (WithLp.fstL 2 ℂ K.E K.E).comp (linearizedRelative M o v J).toSubmodule.subtypeL

/-- Spectrum of the relative form plus identity. Its form on the full
closed domain adds the original inner product to the reversed adjoint-read
pairing. The auxiliary antiunitary only supplies complex graph coordinates. -/
theorem screenRelativeGraph_form_spectrum (F : Fock K hbar) (S : StandardSubspace dialScreen)
    (v : K.E) (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) :
    let M := generated (screenWeylGenerators F S.toClosedSubmodule.toSubmodule)
    let G := relativePairGraph M F.o v
    ∃ D : Spectrum K, D.nonnegative ∧
      (∀ x, x ∈ D.root.domain ↔ ∃ a, (x,a) ∈ G) ∧
      ∀ x a y b, (x,a) ∈ G → (y,b) ∈ G →
        ∀ z, D.form x y z ↔ ⟪x,y⟫_ℂ + ⟪b,a⟫_ℂ = z := by
  intro M G
  let _ : CompleteSpace K.E := K.complete
  obtain ⟨_,hDense,hUnique⟩ := screenRelativeGraph_closed_dense F S v
  let V := linearizedRelative M F.o v J
  let I := relativeInclusion M F.o v J
  let lift (x a : K.E) (h : (x,a) ∈ G) : V :=
    ⟨WithLp.toLp 2 (x,J a), by
      change (x,J.symm (J a)) ∈ G
      rwa [J.symm_apply_apply]⟩
  have hGraph (p : V) : (I p,J.symm p.val.ofLp.2) ∈ G := p.property
  have hI : Function.Injective I := by
    intro p q h
    have he := hUnique (I p) _ _ (hGraph p) (by rw [h]; exact hGraph q)
    apply Subtype.ext
    apply (WithLp.linearEquiv 2 ℂ (K.E × K.E)).injective
    exact Prod.ext h (J.symm.injective he)
  have hId : DenseRange I := by
    apply hDense.mono
    rintro _ ⟨⟨x,a⟩,h,rfl⟩
    exact ⟨lift x a h,rfl⟩
  obtain ⟨D,_,hD,hDom,hForm,_⟩ := QG.Scalar.Fields.closedFormSpectrum hI hId
  refine ⟨D,hD,fun x => ?_,?_⟩
  · rw [hDom]
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨_, hp ▸ hGraph p⟩
    · rintro ⟨a,h⟩
      exact ⟨lift x a h,rfl⟩
  · intro x a y b ha hb z
    change D.form (I (lift x a ha)) (I (lift y b hb)) z ↔ _
    rw [hForm]
    change ⟪WithLp.toLp 2 (x,J a),WithLp.toLp 2 (y,J b)⟫_ℂ = z ↔ _
    rw [WithLp.prod_inner_apply]
    change ⟪x,y⟫_ℂ + ⟪J a,J b⟫_ℂ = z ↔ _
    rw [anti_inner, inner_conj_symm]

/-- The unshifted positive relative operator has the exact closed graph
of squared adjoint reads as its quadratic-form domain and norm. -/
theorem screenRelativeGraph_positive_spectrum (F : Fock K hbar) (S : StandardSubspace dialScreen)
    (v : K.E) (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) :
    let M := generated (screenWeylGenerators F S.toClosedSubmodule.toSubmodule)
    let G := relativePairGraph M F.o v
    ∃ A : Spectrum K, A.nonnegative ∧
      (∀ x, x ∈ A.root.domain ↔ ∃ a, (x,a) ∈ G) ∧
      ∀ x a r, (x,a) ∈ G → Graph A.root x r → ‖r‖ ^ 2 = ‖a‖ ^ 2 := by
  intro M G
  obtain ⟨D,hD,hDom,hForm⟩ := screenRelativeGraph_form_spectrum F S v J
  let A := addSpectrum D (-1)
  have hA : A.nonnegative := by
    apply (nonnegative_iff A).mpr
    intro x y h
    have hDy : Graph D.operator x (y+x) := by
      have ht := addSpectrumGraph D (-1) x (y+x)
      simp only [neg_smul, one_smul, add_neg_cancel_right] at ht
      exact ht.mp h
    have hx := operatorToRoot hD hDy.choose
    obtain ⟨a,ha⟩ := (hDom x).mp hx
    have he := (formOperatorPair hD hx hDy).mp
      ((hForm x a x a ha ha _).mpr rfl)
    rw [inner_add_right, add_comm ⟪x,y⟫_ℂ] at he
    have ha' : ⟪a,a⟫_ℂ = ⟪x,y⟫_ℂ := (add_left_cancel he).symm
    rw [← ha', inner_self_eq_norm_sq_to_K]
    exact_mod_cast sq_nonneg ‖a‖
  have hLaw (x : K.E) : A.law x = Measure.map (fun u : ℝ => u + (-1)) (D.law x) := rfl
  have hMeas : Measurable (fun u : ℝ => u + (-1)) := measurable_id.add_const (-1)
  have hDA (x : K.E) : x ∈ A.root.domain ↔ x ∈ D.root.domain := by
    let := D.finite x
    rw [rootDom hA, rootDom hD, hLaw]
    rw [integrable_map_measure
      (show AEStronglyMeasurable (fun u : ℝ => u) _ from measurable_id.aestronglyMeasurable)
      hMeas.aemeasurable]
    constructor
    · intro h
      have he := h.add (integrable_const (1 : ℝ))
      change Integrable (fun u : ℝ => (u + (-1)) + 1) (D.law x) at he
      simpa only [neg_add_cancel_right] using he
    · intro h
      exact h.add (integrable_const (-1 : ℝ))
  refine ⟨A,hA,fun x => (hDA x).trans (hDom x),?_⟩
  intro x a r ha hr
  let d := D.root ⟨x,(hDom x).mpr ⟨a,ha⟩⟩
  have hd : Graph D.root x d := ⟨(hDom x).mpr ⟨a,ha⟩,rfl⟩
  have hF : D.form x x (⟪x,x⟫_ℂ + ⟪a,a⟫_ℂ) := (hForm x a x a ha ha _).mpr rfl
  obtain ⟨u,w,hu,hw,huw⟩ := hF
  rw [graphUnique hu hd, graphUnique hw hd] at huw
  have hNorm : ‖d‖^2 = ‖x‖^2 + ‖a‖^2 := by
    have h := congrArg Complex.re huw
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (x := d),
      norm_sq_eq_re_inner (𝕜 := ℂ) (x := x), norm_sq_eq_re_inner (𝕜 := ℂ) (x := a)]
    exact h
  let := D.finite x
  rw [rootMoment hA hr, hLaw, integral_map hMeas.aemeasurable
    (show AEStronglyMeasurable (fun u : ℝ => u) _ from measurable_id.aestronglyMeasurable)]
  change ∫ u, u + (-1) ∂D.law x = _
  rw [integral_add ((rootDom hD _).mp hd.choose) (integrable_const _),
    ← rootMoment hD hd, integral_const, lawMass, smul_eq_mul, hNorm]
  ring

end QG.Scalar.Laboratory.Enlargement
