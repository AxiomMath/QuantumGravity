import QG.Scalar.Scattering.Collision.Generators.AnalyticClosure
import QG.Scalar.Scattering.Collision.Occupation.CollisionBoundedPerturbation

/-! Joining self-adjoint collision generators on the energy exhaustion. -/

noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

variable {H : Hilbert}

theorem collision_denseRange_imaginaryShift {T : PartialOp H} (hT : IsSelfAdjoint T)
    (b : ℂ) (hb : b = Complex.I ∨ b = -Complex.I) :
    DenseRange (fun x : T.domain => T x + b • (x : H.E)) := by
  let L := T.toFun + b • T.domain.subtype
  change Dense (LinearMap.range L : Set H.E)
  let K := (LinearMap.range L).topologicalClosure
  have hK : Kᗮ = ⊥ := by
    refine le_antisymm (fun y hy => ?_) bot_le
    have hyAdj : (y, -conj b • y) ∈ T.adjoint.graph := by
      rw [LinearPMap.adjoint_graph_eq_graph_adjoint hT.dense_domain, Submodule.mem_adjoint_iff]
      intro a w haw
      obtain ⟨a', ha⟩ := (LinearPMap.mem_graph_iff' _).mp haw
      have ha₁ : (a' : H.E) = a := congrArg Prod.fst ha
      have ha₂ : T a' = w := congrArg Prod.snd ha
      rw [← ha₁, ← ha₂]
      have h := Submodule.inner_right_of_mem_orthogonal
        ((LinearMap.range L).le_topologicalClosure (LinearMap.mem_range_self L a')) hy
      change ⟪T a' + b • (a' : H.E), y⟫_ℂ = 0 at h
      rw [inner_add_left, inner_smul_left] at h
      simpa only [inner_smul_right, neg_mul, sub_neg_eq_add] using h
    rw [LinearPMap.isSelfAdjoint_def.mp hT] at hyAdj
    have hgraph : Graph T y (-conj b • y) := graphMem.mpr hyAdj
    let y' : T.domain := ⟨y, hgraph.choose⟩
    have he := (LinearPMap.adjoint_isFormalAdjoint hT.dense_domain).symm
    rw [LinearPMap.isSelfAdjoint_def.mp hT] at he
    have h : ⟪-conj b • y, y⟫_ℂ = ⟪y, -conj b • y⟫_ℂ := by
      have hy' := he y' y'
      change ⟪T y', y⟫_ℂ = ⟪y, T y'⟫_ℂ at hy'
      rw [graphValue hgraph y'.property] at hy'
      exact hy'
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    have him := congrArg Complex.im h
    have hsq : ‖y‖ ^ 2 = 0 := by
      rcases hb with rfl | rfl <;>
        simp [Complex.mul_im, pow_two] at him <;> nlinarith
    have hyNorm : ‖y‖ = 0 := by nlinarith only [hsq]
    simp [norm_eq_zero.mp hyNorm]
  have htop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hK
  rw [dense_iff_closure_eq, show closure (LinearMap.range L : Set H.E) = (K : Set H.E) from rfl,
    htop]
  rfl

/-- Local self-adjoint graphs contained in the ambient graph closure suffice
to close the ambient collision generator. The energy cut spaces only enter
through their continuous inclusions and the density of their union. -/
theorem collisionClosure_selfAdjoint_of_local_graphs {ι : Type*}
    (T : PartialOp H) (hD : Dense (T.domain : Set H.E)) (hT : T.IsFormalAdjoint T)
    (E : ι → Hilbert) (J : ∀ i, (E i).E →L[ℂ] H.E)
    (hJ : Dense (⋃ i, Set.range (J i))) (S : ∀ i, PartialOp (E i))
    (hS : ∀ i, IsSelfAdjoint (S i))
    (hgraph : ∀ i v w, Graph (S i) v w → (J i v, J i w) ∈ closure (T.graph : Set _)) :
    IsSelfAdjoint T.closure := by
  apply isSelfAdjoint_closure_of_dense_imaginary_shifts T hD hT
  intro b hb
  let R := Set.range (fun x : T.domain => T x + b • (x : H.E))
  let f : H.E × H.E → H.E := fun z => z.2 + b • z.1
  have hf : Continuous f := continuous_snd.add (continuous_fst.const_smul b)
  have hr : f '' (T.graph : Set (H.E × H.E)) ⊆ R := by
    rintro _ ⟨⟨v,w⟩, hvw, rfl⟩
    obtain ⟨v', hv'⟩ := (LinearPMap.mem_graph_iff' _).mp hvw
    rw [← hv']
    exact ⟨v', rfl⟩
  have hlocal (i : ι) : Set.range (J i) ⊆ closure R := by
    rintro _ ⟨v, rfl⟩
    refine closure_minimal (t := (J i) ⁻¹' closure R) ?_
      (isClosed_closure.preimage (J i).continuous)
      (collision_denseRange_imaginaryShift (hS i) b hb v)
    rintro _ ⟨y, rfl⟩
    have hy := image_closure_subset_closure_image hf
      ⟨_, hgraph i _ _ ⟨y.property, rfl⟩, rfl⟩
    exact closure_mono hr (by simpa only [f, map_add, map_smul] using hy)
  intro v
  exact closure_minimal (Set.iUnion_subset hlocal) isClosed_closure (hJ v)

/-- A bounded perturbation on each energy band suffices even when its
bounds grow with the band. The projected core identities are extended
by closure of the product graph. -/
theorem collisionClosure_selfAdjoint_of_cut_perturbations {ι : Type*}
    (T : PartialOp H) (hD : Dense (T.domain : Set H.E)) (hT : T.IsFormalAdjoint T)
    (A : PartialOp H) (hA : IsSelfAdjoint A) (D : Set H.E) (hcore : IsGraphCore A D)
    (P B : ι → Op H) (hP : Dense (⋃ i, Set.range (P i)))
    (hB : ∀ i, IsSelfAdjoint (B i))
    (hstep : ∀ i v w, v ∈ D → Graph A v w → Graph T (P i v) (P i (w + B i v))) :
    IsSelfAdjoint T.closure := by
  refine collisionClosure_selfAdjoint_of_local_graphs T hD hT (fun _ => H) P hP
    (fun i => addBoundedCollision A (B i))
    (fun i => addBoundedCollision_selfAdjoint hA (hB i)) ?_
  intro i v w hw
  let S := {z : H.E × H.E | z.1 ∈ D ∧ Graph (addBoundedCollision A (B i)) z.1 z.2}
  let f : H.E × H.E → H.E × H.E := Prod.map (P i) (P i)
  have hf : Continuous f := (P i).continuous.prodMap (P i).continuous
  have hsub : f '' S ⊆ (T.graph : Set _) := by
    rintro _ ⟨⟨u,y⟩, ⟨hu,hy⟩, rfl⟩
    have hy' := hstep i u (y - B i u) hu ((addBoundedCollision_graph _ _ _ _).mp hy)
    exact graphMem.mp (by simpa only [sub_add_cancel] using hy')
  have hmem : (v,w) ∈ closure S := (addBoundedCollision_graphCore (B i) hcore v w).mp hw
  exact closure_mono hsub (image_closure_subset_closure_image hf ⟨_, hmem, rfl⟩)

end QG.Scalar.Scattering
