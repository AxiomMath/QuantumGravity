import QG.Recognition.JointDomains
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Bounded resolvents, graph cores, and the small perturbation step of the oscillator wall. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate
namespace QG.Spectral
open ScalarModel
open QG.Recognition (graphMem graphValue)

variable {H : Hilbert}

/-- The graph of `A` is parametrized by the bounded inverse of `A - z`. -/
def InverseAt (A : PartialOp H) (z : ℂ) (R : Op H) : Prop :=
  ∀ v w, Graph A v w ↔ R (w - z • v) = v

variable {A T : PartialOp H} {z : ℂ} {R : Op H}

theorem InverseAt.graph (hR : InverseAt A z R) (x : H.E) :
    Graph A (R x) (x + z • R x) :=
  (hR _ _).mpr (by rw [add_sub_cancel_right])

theorem InverseAt.isClosed (hR : InverseAt A z R) : A.IsClosed := by
  change IsClosed (A.graph : Set (H.E × H.E))
  have he : (A.graph : Set (H.E × H.E)) =
      {p | R (p.2 - z • p.1) = p.1} := by
    ext ⟨v, w⟩
    exact graphMem.symm.trans (hR v w)
  rw [he]
  exact isClosed_eq (by fun_prop) continuous_fst

/-- On the full Hilbert space, the linear map `(T - A)R`, before taking its norm. -/
def resolventDifference (hdom : A.domain = T.domain) (hR : InverseAt A z R) :
    H.E →ₗ[ℂ] H.E :=
  T.toFun.comp (R.toLinearMap.codRestrict T.domain fun x => hdom ▸ (hR.graph x).choose) -
    A.toFun.comp (R.toLinearMap.codRestrict A.domain fun x => (hR.graph x).choose)

theorem resolventDifference_apply (hdom : A.domain = T.domain) (hR : InverseAt A z R)
    (x : H.E) :
    resolventDifference hdom hR x =
      T ⟨R x, hdom ▸ (hR.graph x).choose⟩ - (x + z • R x) :=
  congrArg (T ⟨R x, hdom ▸ (hR.graph x).choose⟩ - ·) (graphValue (hR.graph x) _)

/-- A pointwise norm bound gives the same bound on the continuous operator. -/
theorem exists_boundedResolventDifference (hdom : A.domain = T.domain)
    (hR : InverseAt A z R) {α : ℝ} (hα : 0 ≤ α)
    (hbound : ∀ x, ‖resolventDifference hdom hR x‖ ≤ α * ‖x‖) :
    ∃ B : Op H, B.toLinearMap = resolventDifference hdom hR ∧ ‖B‖ ≤ α := by
  let B : Op H := (resolventDifference hdom hR).mkContinuous α hbound
  exact ⟨B, rfl, B.opNorm_le_bound hα hbound⟩

theorem graph_add_resolventDifference (hdom : A.domain = T.domain) (hR : InverseAt A z R)
    {B : Op H} (hB : B.toLinearMap = resolventDifference hdom hR)
    {v w : H.E} (hv : Graph A v w) :
    Graph T v (w + B (w - z • v)) := by
  have he := (hR v w).mp hv
  have ha : (w - z • v) + z • R (w - z • v) = w := by rw [he, sub_add_cancel]
  have ht := congrFun (congrArg DFunLike.coe hB) (w - z • v)
  change B (w - z • v) = _ at ht
  rw [resolventDifference_apply] at ht
  have hT : T ⟨R (w - z • v), hdom ▸ (hR.graph (w - z • v)).choose⟩ =
      T ⟨v, hdom ▸ hv.choose⟩ :=
    congrArg (fun u : T.domain => T u) (Subtype.ext he)
  rw [hT, ha] at ht
  refine ⟨hdom ▸ hv.choose, ?_⟩
  rw [ht, add_comm w, sub_add_cancel]

/-- Neumann inversion of a same-domain perturbation at any complex shift. -/
theorem inverseAt_perturbation (hdom : A.domain = T.domain) (hR : InverseAt A z R)
    {B : Op H} (hB : B.toLinearMap = resolventDifference hdom hR) (hsmall : ‖B‖ < 1) :
    ∃ U : (Op H)ˣ, (↑U : Op H) = 1 + B ∧ InverseAt T z (R * (↑U⁻¹ : Op H)) := by
  let U := Units.oneSub (-B) (by rwa [norm_neg])
  have hU : (↑U : Op H) = 1 + B := by
    dsimp only [U]
    rw [Units.val_oneSub, sub_neg_eq_add]
  have hleft (x : H.E) : (↑U⁻¹ : Op H) (x + B x) = x := by
    simpa only [mul_apply_eq_comp, hU, add_apply,
      one_apply_eq_self] using
      congrFun (congrArg DFunLike.coe (Units.inv_mul U)) x
  have hright (x : H.E) : (↑U⁻¹ : Op H) x + B ((↑U⁻¹ : Op H) x) = x := by
    simpa only [mul_apply_eq_comp, hU, add_apply,
      one_apply_eq_self] using
      congrFun (congrArg DFunLike.coe (Units.mul_inv U)) x
  refine ⟨U, hU, fun v w => ⟨?_, ?_⟩⟩
  · intro hv
    have hd : v ∈ A.domain := hdom.symm ▸ hv.choose
    let a := A ⟨v, hd⟩
    have ha : Graph A v a := ⟨hd, rfl⟩
    have ht := graphValue (graph_add_resolventDifference hdom hR hB ha) hv.choose
    rw [graphValue hv hv.choose] at ht
    rw [ht, add_sub_right_comm, mul_apply_eq_comp, hleft]
    exact (hR _ _).mp ha
  · intro hv
    simp only [mul_apply_eq_comp] at hv
    let x := (↑U⁻¹ : Op H) (w - z • v)
    have h := graph_add_resolventDifference hdom hR hB (hR.graph x)
    rw [add_sub_cancel_right] at h
    have hx : R x = v := hv
    rw [hx] at h
    have he : x + B x = w - z • v := hright (w - z • v)
    rw [add_right_comm, he, sub_add_cancel] at h
    exact h

/-- A symmetric densely defined operator is self-adjoint if both conjugate
shifted graphs have full range. The two shifts can coincide. -/
theorem selfAdjoint_of_shift_surjective (hd : Dense (T.domain : Set H.E))
    (hs : T.IsFormalAdjoint T)
    (h₁ : ∀ x : H.E, ∃ v, Graph T v (x + z • v))
    (h₂ : ∀ x : H.E, ∃ v, Graph T v (x + star z • v)) :
    IsSelfAdjoint T := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) (LinearPMap.IsFormalAdjoint.le_adjoint hd hs)
  intro p hp
  obtain ⟨v, rfl⟩ := (LinearPMap.mem_graph_iff' _).mp hp
  let x : H.E := v
  let y := T.adjoint v
  obtain ⟨u, hu⟩ := h₁ (y - z • x)
  let uD : T.domain := ⟨u, hu.choose⟩
  have hy : y - T uD = z • (x - u) := by
    rw [graphValue hu uD.property, smul_sub]
    abel
  have horth (a : T.domain) :
      ⟪x - u, T a - star z • (a : H.E)⟫_ℂ = 0 := by
    have he : ⟪x - u, T a⟫_ℂ = ⟪y - T uD, (a : H.E)⟫_ℂ := by
      rw [inner_sub_left, inner_sub_left, LinearPMap.adjoint_isFormalAdjoint hd v a, hs uD a]
    rw [inner_sub_right, he, hy, inner_smul_left, inner_smul_right, starRingEnd_apply, sub_self]
  obtain ⟨b, hb⟩ := h₂ (x - u)
  have hz := horth ⟨b, hb.choose⟩
  change ⟪x - u, T ⟨b, hb.choose⟩ - star z • b⟫_ℂ = 0 at hz
  rw [graphValue hb hb.choose, add_sub_cancel_right] at hz
  have he : x = u := sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hz)
  apply graphMem.mp
  change Graph T x y
  have hw : y - z • x + z • u = y := by rw [he, sub_add_cancel]
  rw [he]
  exact hw ▸ hu

theorem selfAdjoint_of_inverseAt_conj (hd : Dense (T.domain : Set H.E))
    (hs : T.IsFormalAdjoint T) {S₁ S₂ : Op H}
    (h₁ : InverseAt T z S₁) (h₂ : InverseAt T (star z) S₂) : IsSelfAdjoint T :=
  selfAdjoint_of_shift_surjective hd hs (fun x => ⟨_, h₁.graph x⟩) (fun x => ⟨_, h₂.graph x⟩)

/-- The bounded graph inverse determines both equations for a shifted operator. -/
theorem inverseAt_iff :
    InverseAt A z R ↔
      (∀ x : H.E, Graph A (R x) (x + z • R x)) ∧
      (∀ v w, Graph A v w → R (w - z • v) = v) := by
  refine ⟨fun h => ⟨h.graph, fun v w => (h v w).mp⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ v w
  exact ⟨h₂ v w, fun e => by simpa only [e, sub_add_cancel] using h₁ (w - z • v)⟩

/-- Compactness passes through the bounded factor in the Neumann inverse. -/
theorem compact_inverseAt_perturbation (hdom : A.domain = T.domain) (hR : InverseAt A z R)
    (hc : IsCompactOperator R) {B : Op H}
    (hB : B.toLinearMap = resolventDifference hdom hR) (hsmall : ‖B‖ < 1) :
    ∃ S : Op H, IsCompactOperator S ∧ InverseAt T z S := by
  obtain ⟨U, _, hS⟩ := inverseAt_perturbation hdom hR hB hsmall
  exact ⟨_, hc.comp_clm (↑U⁻¹ : Op H), hS⟩

/-- A graph core approximates graph pairs in the product topology. -/
def IsGraphCore (A : PartialOp H) (D : Set H.E) : Prop :=
  ∀ v w, Graph A v w ↔ (v, w) ∈ closure
    {p : H.E × H.E | p.1 ∈ D ∧ Graph A p.1 p.2}

/-- The continuous graph transformation preserves core approximation. -/
theorem graphCore_perturbation (hdom : A.domain = T.domain) (hR : InverseAt A z R)
    {B S : Op H} (hB : B.toLinearMap = resolventDifference hdom hR)
    (hS : InverseAt T z S) {D : Set H.E} (hcore : IsGraphCore A D) : IsGraphCore T D := by
  let E : Set (H.E × H.E) := {p | p.1 ∈ D ∧ Graph A p.1 p.2}
  let F : Set (H.E × H.E) := {p | p.1 ∈ D ∧ Graph T p.1 p.2}
  let f : H.E × H.E → H.E × H.E := fun p => (p.1, p.2 + B (p.2 - z • p.1))
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have himage : f '' E ⊆ F := by
    rintro _ ⟨⟨u, a⟩, ⟨hu, ha⟩, rfl⟩
    exact ⟨hu, graph_add_resolventDifference hdom hR hB ha⟩
  intro v w
  change Graph T v w ↔ (v, w) ∈ closure F
  constructor
  · intro hv
    let a := A ⟨v, hdom.symm ▸ hv.choose⟩
    have ha : Graph A v a := ⟨_, rfl⟩
    have ht := graphValue (graph_add_resolventDifference hdom hR hB ha) hv.choose
    rw [graphValue hv hv.choose] at ht
    have hp : f (v, a) = (v, w) := Prod.ext rfl ht.symm
    rw [← hp]
    apply closure_mono himage
    apply image_closure_subset_closure_image hf
    exact ⟨(v, a), (hcore _ _).mp ha, rfl⟩
  · apply fun hw => graphMem.mpr (closure_minimal (t := (T.graph : Set (H.E × H.E)))
      (fun _ hp => graphMem.mp hp.2) hS.isClosed hw)

/-- The real wall shift transfers compactness and self-adjointness. -/
theorem wall_perturbation (hdom : A.domain = T.domain) (hd : Dense (A.domain : Set H.E))
    (hs : T.IsFormalAdjoint T) (c : ℝ) (hR : InverseAt A (-(c : ℂ)) R)
    (hc : IsCompactOperator R) {B : Op H}
    (hB : B.toLinearMap = resolventDifference hdom hR) (hsmall : ‖B‖ < 1) :
    ∃ S : Op H, IsCompactOperator S ∧ InverseAt T (-(c : ℂ)) S ∧
      IsSelfAdjoint T ∧ ∀ D, IsGraphCore A D → IsGraphCore T D := by
  obtain ⟨S, hcomp, hS⟩ := compact_inverseAt_perturbation hdom hR hc hB hsmall
  have hr : star (-(c : ℂ)) = -(c : ℂ) := by simp
  exact ⟨S, hcomp, hS, selfAdjoint_of_inverseAt_conj (hdom ▸ hd) hs hS (hr.symm ▸ hS),
    fun _ => graphCore_perturbation hdom hR hB hS⟩

/-- The wall theorem with the pointwise bound used to construct the bounded difference. -/
theorem wall_perturbation_of_bound (hdom : A.domain = T.domain)
    (hd : Dense (A.domain : Set H.E)) (hs : T.IsFormalAdjoint T) (c : ℝ)
    (hR : InverseAt A (-(c : ℂ)) R) (hc : IsCompactOperator R)
    {α : ℝ} (hα : 0 ≤ α) (hsmall : α < 1)
    (hbound : ∀ x, ‖resolventDifference hdom hR x‖ ≤ α * ‖x‖) :
    ∃ S : Op H, IsCompactOperator S ∧ InverseAt T (-(c : ℂ)) S ∧
      IsSelfAdjoint T ∧ ∀ D, IsGraphCore A D → IsGraphCore T D := by
  obtain ⟨B, hB, hnorm⟩ := exists_boundedResolventDifference hdom hR hα hbound
  exact wall_perturbation hdom hd hs c hR hc hB (hnorm.trans_lt hsmall)

/-- Applying the same Neumann argument at conjugate shifts gives both ranges. -/
theorem perturbation_at_conj (hdom : A.domain = T.domain) (hd : Dense (A.domain : Set H.E))
    (hs : T.IsFormalAdjoint T) {R₁ R₂ B₁ B₂ : Op H}
    (h₁ : InverseAt A z R₁) (h₂ : InverseAt A (star z) R₂)
    (hB₁ : B₁.toLinearMap = resolventDifference hdom h₁) (hl₁ : ‖B₁‖ < 1)
    (hB₂ : B₂.toLinearMap = resolventDifference hdom h₂) (hl₂ : ‖B₂‖ < 1) :
    ∃ S₁ S₂ : Op H, InverseAt T z S₁ ∧ InverseAt T (star z) S₂ ∧ IsSelfAdjoint T := by
  obtain ⟨_, _, hS₁⟩ := inverseAt_perturbation hdom h₁ hB₁ hl₁
  obtain ⟨_, _, hS₂⟩ := inverseAt_perturbation hdom h₂ hB₂ hl₂
  exact ⟨_, _, hS₁, hS₂, selfAdjoint_of_inverseAt_conj (hdom ▸ hd) hs hS₁ hS₂⟩

end QG.Spectral
