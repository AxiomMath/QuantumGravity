import QG.Spectral.Perturbation

/-! The operator associated to a Hilbert form space with a dense injective embedding. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Spectral
open ScalarModel
open QG.Recognition (everywhereGraph graphMem)

variable {H : Hilbert} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (J : V →L[ℂ] H.E)

/-- A dense embedding has an injective adjoint. -/
theorem form_adjoint_injective (hJ : DenseRange J) : Function.Injective J.adjoint := by
  intro x y hxy
  apply hJ.eq_of_inner_right ℂ
  intro u
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_right, hxy]

/-- The lifts of the operator domain to the form space are dense in the form norm. -/
theorem form_adjoint_denseRange (hJ : Function.Injective J) : DenseRange J.adjoint := by
  change Dense (J.adjoint.range : Set V)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  have hker : J.ker = ⊥ := LinearMap.ker_eq_bot.mpr (show Function.Injective J.toLinearMap from hJ)
  rw [← J.orthogonal_ker, hker, Submodule.bot_orthogonal_eq_top]

/-- The partial inverse of the bounded map `JJ*`. -/
def formOperator : PartialOp H := (everywhere (J.comp J.adjoint)).inverse

theorem formOperator_inverseAt (hJ : DenseRange J) :
    InverseAt (formOperator J) 0 (J.comp J.adjoint) := by
  have hinj : Function.Injective (J ∘ J.adjoint) :=
    J.self_comp_adjoint_injective_iff.mpr (form_adjoint_injective J hJ)
  have hker : (everywhere (J.comp J.adjoint)).ker = ⊥ := by
    apply LinearPMap.ker_eq_bot.mpr
    intro x y hxy
    exact Subtype.ext (hinj hxy)
  intro v w
  rw [zero_smul, sub_zero, graphMem, formOperator, LinearPMap.inverse_graph hker,
    Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap]
  exact graphMem.symm.trans (everywhereGraph _)

theorem formOperator_graph_eq (hJ : DenseRange J) (v w : H.E) :
    Graph (formOperator J) v w ↔ J (J.adjoint w) = v := by
  rw [formOperator_inverseAt J hJ v w, zero_smul, sub_zero]
  rfl

theorem formOperator_graph (hJ : DenseRange J) (v w : H.E) :
    Graph (formOperator J) v w ↔
      ∃ u : V, J u = v ∧ ∀ x : V, ⟪x, u⟫_ℂ = ⟪J x, w⟫_ℂ := by
  rw [formOperator_graph_eq J hJ v w]
  constructor
  · exact fun hv => ⟨J.adjoint w, hv, fun x => J.adjoint_inner_right x w⟩
  · rintro ⟨u, hv, hu⟩
    have he : u = J.adjoint w :=
      ext_inner_left ℂ fun x => (hu x).trans (J.adjoint_inner_right x w).symm
    exact he ▸ hv

theorem formOperator_domain (hJ : DenseRange J) :
    (formOperator J).domain = (J.comp J.adjoint).range := by
  ext v
  change v ∈ (formOperator J).domain ↔ ∃ w, (J.comp J.adjoint) w = v
  constructor
  · intro hv
    let w := formOperator J ⟨v, hv⟩
    have hg : Graph (formOperator J) v w := ⟨hv, rfl⟩
    exact ⟨w, by simpa only [zero_smul, sub_zero] using (formOperator_inverseAt J hJ _ _).mp hg⟩
  · rintro ⟨w, rfl⟩
    exact ((formOperator_inverseAt J hJ).graph w).choose

theorem formOperator_selfAdjoint (hJi : Function.Injective J) (hJ : DenseRange J) :
    IsSelfAdjoint (formOperator J) := by
  have hd : Dense ((formOperator J).domain : Set H.E) := by
    rw [formOperator_domain J hJ]
    change Dense (Set.range (J ∘ J.adjoint))
    rw [Set.range_comp]
    exact hJ.dense_image J.continuous (form_adjoint_denseRange J hJi)
  have hs : (formOperator J).IsFormalAdjoint (formOperator J) := by
    intro v w
    have he (x : (formOperator J).domain) : J (J.adjoint (formOperator J x)) = (x : H.E) :=
      (formOperator_graph_eq J hJ _ _).mp ⟨x.property, rfl⟩
    rw [← he v, ← he w, ← J.adjoint_inner_left, ← J.adjoint_inner_right]
  have hR := formOperator_inverseAt J hJ
  have hconj : InverseAt (formOperator J) (star (0 : ℂ)) (J.comp J.adjoint) := by
    simpa only [star_zero] using hR
  exact selfAdjoint_of_inverseAt_conj hd hs hR hconj

theorem formOperator_re_inner (hJ : DenseRange J) {v w : H.E}
    (h : Graph (formOperator J) v w) : (⟪v, w⟫_ℂ).re = ‖J.adjoint w‖ ^ 2 := by
  have hv := (formOperator_graph_eq J hJ _ _).mp h
  rw [← hv, ← J.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem formOperator_nonnegative (hJ : DenseRange J) {v w : H.E}
    (h : Graph (formOperator J) v w) : 0 ≤ (⟪v, w⟫_ℂ).re := by
  rw [formOperator_re_inner J hJ h]
  exact sq_nonneg _

theorem formOperator_lower_bound (hJ : DenseRange J) {v w : H.E}
    (h : Graph (formOperator J) v w) : ‖v‖ ^ 2 ≤ ‖J‖ ^ 2 * (⟪v, w⟫_ℂ).re := by
  have hv := (formOperator_graph_eq J hJ _ _).mp h
  have hb := J.le_opNorm (J.adjoint w)
  rw [hv] at hb
  rw [formOperator_re_inner J hJ h, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem formOperator_inverse_compact (hc : IsCompactOperator J) :
    IsCompactOperator (J.comp J.adjoint) :=
  hc.comp_clm J.adjoint

variable {T : PartialOp H} {z : ℂ} {R : Op H}

/-- A graph core is dense after applying the shifted operator on its graph. -/
theorem InverseAt.isGraphCore_iff_dense_preimage (hR : InverseAt T z R) (D : Set H.E) :
    IsGraphCore T D ↔ Dense (R ⁻¹' D) := by
  let S : Set (H.E × H.E) := {p | p.1 ∈ D ∧ Graph T p.1 p.2}
  let f : H.E × H.E → H.E := fun p => p.2 - z • p.1
  have hf : Continuous f := by dsimp only [f]; fun_prop
  let g : H.E → H.E × H.E := fun x => (R x, x + z • R x)
  have hg : Continuous g := by dsimp only [g]; fun_prop
  constructor
  · intro hcore x
    have hx : g x ∈ closure S := (hcore _ _).mp (hR.graph x)
    have him : f '' S ⊆ R ⁻¹' D := by
      rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
      change R (w - z • v) ∈ D
      rwa [(hR _ _).mp hw]
    have hy : f (g x) ∈ closure (f '' S) :=
      image_closure_subset_closure_image hf ⟨_, hx, rfl⟩
    rw [show f (g x) = x from add_sub_cancel_right _ _] at hy
    exact closure_mono him hy
  · intro hd v w
    change Graph T v w ↔ (v, w) ∈ closure S
    constructor
    · intro hv
      have hy : g (w - z • v) = (v, w) := by
        change (R (w - z • v), (w - z • v) + z • R (w - z • v)) = (v, w)
        rw [(hR _ _).mp hv, sub_add_cancel]
      rw [← hy]
      have him : g '' (R ⁻¹' D) ⊆ S := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hx, hR.graph x⟩
      exact closure_mono him (image_closure_subset_closure_image hg ⟨_, hd _, rfl⟩)
    · intro hp
      exact graphMem.mpr (closure_minimal (t := (T.graph : Set (H.E × H.E)))
        (fun _ hx => graphMem.mp hx.2) hR.isClosed hp)

theorem formOperator_graphCore_iff_dense_image (hJ : DenseRange J) (D : Set H.E) :
    IsGraphCore (formOperator J) D ↔ Dense
      {w : H.E | ∃ v ∈ D, Graph (formOperator J) v w} := by
  rw [(formOperator_inverseAt J hJ).isGraphCore_iff_dense_preimage D]
  have he : {w : H.E | ∃ v ∈ D, Graph (formOperator J) v w} = (J.comp J.adjoint) ⁻¹' D := by
    ext w
    change (∃ v ∈ D, Graph (formOperator J) v w) ↔ J (J.adjoint w) ∈ D
    simp only [formOperator_graph_eq J hJ]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw => ⟨_, hw, rfl⟩⟩
  rw [he]

end QG.Spectral
