import QG.Scalar.Geometry.Dirichlet.InverseHilbert

/-! Strong gradient completions. The vector norm uses the longitudinal
derivative, equivalent to the full gradient by the flat Korn estimate.
Each order counts all ordered derivative tuples, including order zero. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Geometry
namespace Dirichlet

open QG.Geometry ScalarModel

set_option synthInstance.maxSize 2048

abbrev Jets (s : ℕ) := PiLp 2 (fun _ : Orders s => TensorL2)

def scalarJets (s : ℕ) : Test →L[ℝ] Jets s :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a => scalarGradient ∘L testDerivatives (List.ofFn a.2)

def vectorTestD (a : List Axis) : (Axis → Test) →L[ℝ] (Axis → Test) :=
  ContinuousLinearMap.pi fun i => testDerivatives a ∘L ContinuousLinearMap.proj i

def vectorJets (s : ℕ) : (Axis → Test) →L[ℝ] Jets s :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a => longGradient ∘L vectorTestD (List.ofFn a.2)

theorem scalarJets_apply (s : ℕ) (f : Test) (a : Orders s) :
    scalarJets s f a = scalarGradient (testDerivatives (List.ofFn a.2) f) := rfl

theorem vectorJets_apply (s : ℕ) (f : Axis → Test) (a : Orders s) :
    vectorJets s f a = longGradient (vectorTestD (List.ofFn a.2) f) := rfl

def scalarSpace (s : ℕ) : Submodule ℝ (Jets s) :=
  (LinearMap.range (scalarJets s).toLinearMap).topologicalClosure

def vectorSpace (s : ℕ) : Submodule ℝ (Jets s) :=
  (LinearMap.range (vectorJets s).toLinearMap).topologicalClosure

abbrev ScalarCompletion (s : ℕ) := ↥(scalarSpace s)
abbrev VectorField (s : ℕ) := ↥(vectorSpace s)
abbrev Potential (s : ℕ) := ScalarCompletion s × VectorField s
abbrev Auxiliary (s : ℕ) := Potential s × Potential s

instance scalarComplete (s : ℕ) : CompleteSpace (ScalarCompletion s) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance vectorComplete (s : ℕ) : CompleteSpace (VectorField s) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def includeScalar (s : ℕ) : Test →L[ℝ] ScalarCompletion s :=
  (scalarJets s).codRestrict _ fun f => Submodule.le_topologicalClosure _ ⟨f, rfl⟩

def includeVector (s : ℕ) : (Axis → Test) →L[ℝ] VectorField s :=
  (vectorJets s).codRestrict _ fun f => Submodule.le_topologicalClosure _ ⟨f, rfl⟩

theorem dense_scalar (s : ℕ) : DenseRange (includeScalar s) := by
  intro y
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact y.property

theorem dense_vector (s : ℕ) : DenseRange (includeVector s) := by
  intro y
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact y.property

theorem scalar_order_bound (s : ℕ) (a : Orders s) (f : Test) :
    ‖scalarGradient (testDerivatives (List.ofFn a.2) f)‖ ≤ ‖includeScalar s f‖ :=
  PiLp.norm_apply_le (scalarJets s f) a

theorem vector_order_bound (s : ℕ) (a : Orders s) (Y : Axis → Test) :
    ‖vectorGradient (vectorTestD (List.ofFn a.2) Y)‖ ≤ ‖includeVector s Y‖ :=
  (long_bound _).trans (PiLp.norm_apply_le (vectorJets s Y) a)

def includePotential (s : ℕ) : (Test × (Axis → Test)) →L[ℝ] Potential s :=
  (includeScalar s).prodMap (includeVector s)

def includeAux (s : ℕ) : TestAux →L[ℝ] Auxiliary s :=
  (includePotential s).prodMap (includePotential s)

set_option maxHeartbeats 900000 in
theorem dense_aux (s : ℕ) : DenseRange (includeAux s) := by
  have hp : DenseRange (includePotential s) := (dense_scalar s).prodMap (dense_vector s)
  exact hp.prodMap hp

def differentiate (a : List Axis) : TestAux →L[ℝ] TestAux :=
  let D := (testDerivatives a).prodMap (vectorTestD a)
  D.prodMap D

variable {s : ℕ}

def pairing (p q : Auxiliary s) : ℝ :=
  ⟪p.1.1, q.1.1⟫_ℝ + ⟪p.1.2, q.1.2⟫_ℝ + ⟪p.2.1, q.2.1⟫_ℝ + ⟪p.2.2, q.2.2⟫_ℝ

theorem pairing_separates {p : Auxiliary s} (h : ∀ q, pairing p q = 0) : p = 0 := by
  have hp := h p
  simp only [pairing, real_inner_self_eq_norm_sq] at hp
  have hn {x y z w : ℝ} (he : x^2 + y^2 + z^2 + w^2 = 0) :
      x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
    have hh : x^2 = 0 ∧ y^2 = 0 ∧ z^2 = 0 ∧ w^2 = 0 :=
      ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    simpa only [sq_eq_zero_iff] using hh
  obtain ⟨hu, hY, hn', hV⟩ := hn hp
  exact Prod.ext (Prod.ext (norm_eq_zero.mp hu) (norm_eq_zero.mp hY))
    (Prod.ext (norm_eq_zero.mp hn') (norm_eq_zero.mp hV))

theorem pairing_dense {p : Auxiliary s} (h : ∀ a, pairing p (includeAux s a) = 0) : p = 0 := by
  have hc : Continuous (pairing p) := by unfold pairing; fun_prop
  have he : pairing p = fun _ => 0 := (dense_aux s).equalizer hc continuous_const (funext h)
  exact pairing_separates (fun q => congrFun he q)

end Dirichlet
end QG.Scalar.Geometry
