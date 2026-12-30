import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRealWeightedCore
import QG.Scalar.Fields.Operators.ClosedFormSpectrum

/-! Spectral realization of the amplified coherent graph on the original Fock carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private sumPair weightedPairs quarter_sum_range_dense from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterCore
open private coherentPairs coherentPairs_mem_iff from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOccupationWeight
open private screenExp_denseDomain_total from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWeighted

variable {H : Hilbert} {hbar : ℝ}

private theorem graph_pair_norm_le (D : Spectrum H) (hD : D.nonnegative)
    {x y : H.E} (h : Graph D.operator x y) : ‖x‖ ≤ ‖x+y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := (nonnegative_iff D).mp hD _ _ h
  have hs : ‖x‖ * ‖x‖ ≤ ‖x‖ * ‖x+y‖ := calc
    _ = (⟪x,x⟫_ℂ).re := by rw [← pow_two, norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
    _ ≤ (⟪x,x+y⟫_ℂ).re := by rw [inner_add_right, Complex.add_re]; linarith
    _ ≤ ‖⟪x,x+y⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ _ := norm_inner_le_norm _ _
  exact le_of_mul_le_mul_left hs (norm_pos_iff.mpr hx)

private theorem closed_graph_eq_of_dense_pair_sums (D : Spectrum H) (hD : D.nonnegative)
    (G : Submodule ℂ (H.E × H.E)) (hG : IsClosed (G : Set (H.E × H.E)))
    (hle : G ≤ D.operator.graph) (hd : Dense (G.map sumPair : Set H.E)) :
    G = D.operator.graph := by
  refine le_antisymm hle ?_
  rintro ⟨x,y⟩ hxy
  obtain ⟨w,hw,hT⟩ := mem_closure_iff_seq_limit.mp (hd (x+y))
  choose p hp hEq using hw
  have hSum : Tendsto (fun n => (p n).1 + (p n).2) atTop (𝓝 (x+y)) := by
    apply hT.congr
    intro n
    exact (hEq n).symm
  have hX : Tendsto (fun n => (p n).1) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hs := (hSum.sub (tendsto_const_nhds (x := x+y))).norm
    simp only [sub_self, norm_zero] at hs
    apply squeeze_zero (fun _ => dist_nonneg) _ hs
    intro n
    rw [dist_eq_norm, add_sub_add_comm]
    exact graph_pair_norm_le D hD (graphSub (graphMem.mpr (hle (hp n))) (graphMem.mpr hxy))
  have hY : Tendsto (fun n => (p n).2) atTop (𝓝 y) := by
    have hy := hSum.sub hX
    rw [add_sub_cancel_left] at hy
    exact hy.congr fun n => add_sub_cancel_left (p n).1 (p n).2
  exact hG.mem_of_tendsto (hX.prodMk_nhds hY) (Eventually.of_forall hp)

private theorem dense_weighted_pair_sums (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (f : ℝ → ℝ) (hf : Measurable f) (hpos : ∀ k, 0 < f k) :
    Dense ((weightedPairs F (KR.mult (fun k => (f k : ℂ)))).map sumPair : Set H.E) := by
  let ψ (k : ℝ) := 4 * Real.log (f k)
  have hψ : Measurable ψ := by unfold ψ; fun_prop
  let L := (marginal KR hψ).spectral
  have he : L.mult (enclosureExpSymbol (1/4)) = KR.mult (fun k => (f k : ℂ)) := by
    apply graphExt
    intro a b
    change Graph ((marginal KR hψ).spectral.mult (enclosureExpSymbol (1/4))) a b ↔ _
    rw [marginalGraph KR hψ (enclosureExpSymbol_measurable _)]
    have hFun : enclosureExpSymbol (1/4) ∘ ψ = fun k => (f k : ℂ) := by
      funext k
      change (Real.exp ((1/4 : ℝ) * (4 * Real.log (f k))) : ℂ) = (f k : ℂ)
      rw [show (1/4 : ℝ) * (4 * Real.log (f k)) = Real.log (f k) by ring, Real.exp_log (hpos k)]
    rw [hFun]
  simpa only [he] using quarter_sum_range_dense F L

set_option maxHeartbeats 1800000 in
/-- The closed coherent graph of a real one-particle weight at least one is
the exact positive spectral graph associated with its Fock square-root form. -/
theorem positive_coherentWeight_spectrum (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (f : ℝ → ℝ) (hf : Measurable f) (hpos : ∀ k, 1 ≤ f k) :
    ∃ D : Spectrum H, D.nonnegative ∧
      coherentWeightGraph F (KR.mult (fun k => (f k : ℂ))) =
        (D.operator.graph : Set (H.E × H.E)) := by
  let _ : CompleteSpace areaEnclosureScreenHilbert.E := areaEnclosureScreenHilbert.complete
  let r (k : ℝ) := Real.sqrt (f k)
  let g : ℝ → ℂ := fun k => r k
  let B := KR.mult g
  have hg : Measurable g := by unfold g r; fun_prop
  have hfc : Measurable (fun k => (f k : ℂ)) := by fun_prop
  have hB : IsSelfAdjoint B := KR.real r (Real.continuous_sqrt.measurable.comp hf)
  let G := coherentPairs F B
  let : CompleteSpace G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let I : G →L[ℂ] H.E :=
    (WithLp.fstL 2 ℂ H.E H.E).comp G.subtypeL
  have hI : Function.Injective I := by
    intro p q hp
    have h₁ := (coherentPairs_mem_iff F B p.val).mp p.property
    have h₂ := (coherentPairs_mem_iff F B q.val).mp q.property
    have he : p.val.ofLp.1 = q.val.ofLp.1 := hp
    have hv : p.val.ofLp.2 = q.val.ofLp.2 := by
      change (q.val.ofLp.1,q.val.ofLp.2) ∈ coherentWeightGraph F B at h₂
      rw [← he] at h₂
      exact coherentWeightGraph_unique F B hB.dense_domain (symmetricOfSelfAdjoint hB) h₁ h₂
    exact Subtype.ext ((WithLp.linearEquiv 2 ℂ (H.E × H.E)).injective (Prod.ext he hv))
  have hId : DenseRange I := by
    change Dense (I.range : Set H.E)
    apply ((totalSpan _).mp (screenExp_denseDomain_total F B hB.dense_domain)).mono
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have ha : Graph B (a : dialScreen) (B a) := ⟨a.property,rfl⟩
    exact ⟨⟨WithLp.toLp 2 (screenExp F a,screenExp F (B a)),
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,B a,ha,rfl⟩)⟩,rfl⟩
  obtain ⟨Q,hQ,_,_,_,_⟩ := QG.Scalar.Fields.closedFormSpectrum hI hId
  let D := addSpectrum Q (-1)
  have hExact (v w : H.E) : Graph D.operator v w ↔
      ∃ p : G, I p = v ∧ ∀ q : G, ⟪q.val.ofLp.2,p.val.ofLp.2⟫_ℂ = ⟪I q,w⟫_ℂ := by
    rw [show Graph D.operator v w ↔ Graph Q.operator v (w+v) by
      simpa only [neg_smul, one_smul, add_neg_cancel_right] using addSpectrumGraph Q (-1) v (w+v),
      hQ, formOperator_graph I hId]
    constructor
    · rintro ⟨p,rfl,hp⟩
      refine ⟨p,rfl,fun q => ?_⟩
      specialize hp q
      rw [show ⟪q,p⟫_ℂ = ⟪q.val.ofLp.1,p.val.ofLp.1⟫_ℂ +
        ⟪q.val.ofLp.2,p.val.ofLp.2⟫_ℂ from WithLp.prod_inner_apply _ _, inner_add_right,
        add_comm ⟪I q,w⟫_ℂ] at hp
      exact add_left_cancel hp
    · rintro ⟨p,rfl,hp⟩
      refine ⟨p,rfl,fun q => ?_⟩
      rw [show ⟪q,p⟫_ℂ = ⟪q.val.ofLp.1,p.val.ofLp.1⟫_ℂ +
        ⟪q.val.ofLp.2,p.val.ofLp.2⟫_ℂ from WithLp.prod_inner_apply _ _,
        hp q, inner_add_right, add_comm]
      rfl
  have hN : D.nonnegative := by
    apply (nonnegative_iff D).mpr
    intro v w hv
    obtain ⟨p,rfl,hp⟩ := (hExact v w).mp hv
    rw [← hp p, inner_self_eq_norm_sq_to_K]
    exact_mod_cast sq_nonneg ‖p.val.ofLp.2‖
  let A := KR.mult (fun k => (f k : ℂ))
  have hInc : coherentWeightGraph F A ⊆ (D.operator.graph : Set (H.E × H.E)) := by
    apply coherentWeightGraph_le_graph F A D.operator (multClosed D freqMeas)
    intro a b hab
    obtain ⟨c,hc,_⟩ := graphOfDomination hg hfc hab zero_le_one
      (Eventually.of_forall fun k => by
        have hk : 0 ≤ f k := zero_le_one.trans (hpos k)
        simp only [g,r,Complex.norm_real, Real.norm_of_nonneg hk,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) hk).mp
        rw [Real.sq_sqrt hk]
        nlinarith [mul_nonneg hk (sub_nonneg.mpr (hpos k))])
    have hcb : Graph B c b := by
      apply (graphProduct hg hg hc).mpr
      have he : g * g = fun k => (f k : ℂ) := by
        funext k
        simp only [Pi.mul_apply,g,r,← Complex.ofReal_mul,Real.mul_self_sqrt (zero_le_one.trans (hpos k))]
      rwa [he]
    let p : G := ⟨WithLp.toLp 2 (screenExp F a,screenExp F c),
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,c,hc,rfl⟩)⟩
    apply (hExact _ _).mpr
    refine ⟨p,rfl,fun q => ?_⟩
    let C : Set (H.E × H.E) :=
      {w | ⟪w.2,screenExp F c⟫_ℂ = ⟪w.1,screenExp F b⟫_ℂ}
    change q.val.ofLp ∈ C
    have hClosed : IsClosed C := isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const)
    apply closure_minimal _ hClosed ((coherentPairs_mem_iff F B q.val).mp q.property)
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨d,e,he,rfl⟩ := hw
      change ⟪screenExp F e,screenExp F c⟫_ℂ = ⟪screenExp F d,screenExp F b⟫_ℂ
      rw [screenExp_inner, screenExp_inner, symmetricPair (symmetricOfSelfAdjoint hB) he hcb]
    | zero => simp [C]
    | add u v _ _ hu hv =>
      change ⟪u.2 + v.2,screenExp F c⟫_ℂ = ⟪u.1 + v.1,screenExp F b⟫_ℂ
      rw [inner_add_left, inner_add_left, show ⟪u.2,screenExp F c⟫_ℂ = _ from hu,
        show ⟪v.2,screenExp F c⟫_ℂ = _ from hv]
    | smul z u _ hu =>
      change ⟪z • u.2,screenExp F c⟫_ℂ = ⟪z • u.1,screenExp F b⟫_ℂ
      rw [inner_smul_left, inner_smul_left, show ⟪u.2,screenExp F c⟫_ℂ = _ from hu]
  refine ⟨D,hN,?_⟩
  exact congrArg (fun L : Submodule ℂ (H.E × H.E) => (L : Set (H.E × H.E)))
    (closed_graph_eq_of_dense_pair_sums D hN (weightedPairs F A)
      (Submodule.isClosed_topologicalClosure _) hInc
      (dense_weighted_pair_sums F KR f hf fun k => zero_lt_one.trans_le (hpos k)))

end QG.Scalar.Laboratory.Enlargement
