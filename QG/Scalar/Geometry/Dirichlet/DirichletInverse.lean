import QG.Scalar.Geometry.Dirichlet.DirichletSpace

/-! Inverting the actual flat Hessian after Riesz representation in each
of the four strong Dirichlet slots. The same rotation works at every order. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Geometry
namespace Dirichlet
open ScalarModel QG.Geometry Canonical

set_option synthInstance.maxSize 2048

private def rotate (c : Constants) (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ((U × V) × (U × V)) ≃L[ℝ] ((U × V) × (U × V)) where
  toFun p := (((-c.gamma⁻¹) • p.1.1 + (-2/c.gamma) • p.2.1,
      (2*c.gamma) • p.1.2 + p.2.2), (-2/c.gamma) • p.1.1, p.1.2)
  invFun p := (((-c.gamma/2) • p.2.1, p.2.2),
      (-c.gamma/2) • p.1.1 + (c.gamma/4) • p.2.1, p.1.2 - (2*c.gamma) • p.2.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, smul_add]
    exact Prod.ext (Prod.ext (by module) (by module)) rfl
  map_smul' a p := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_add]
    exact Prod.ext (Prod.ext (by module) (by module)) (Prod.ext (by module) rfl)
  left_inv p := by
    have hγ := (gamma_pos c).ne'
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)
    · dsimp only
      rw [smul_smul, show (-c.gamma/2) * (-2/c.gamma) = 1 by field_simp, one_smul]
    · simp only [smul_add, smul_smul]
      rw [add_right_comm, ← add_smul,
        show (-c.gamma/2) * (-c.gamma⁻¹) + c.gamma/4 * (-2/c.gamma) = 0 by field_simp; ring,
        show (-c.gamma/2) * (-2/c.gamma) = 1 by field_simp, zero_smul, zero_add, one_smul]
    · exact add_sub_cancel_left _ _
  right_inv p := by
    have hγ := (gamma_pos c).ne'
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl)
    · simp only [smul_add, smul_smul]
      rw [add_left_comm, ← add_smul,
        show -c.gamma⁻¹ * (-c.gamma/2) + (-2/c.gamma) * (c.gamma/4) = 0 by field_simp; ring,
        show (-2/c.gamma) * (-c.gamma/2) = 1 by field_simp, zero_smul, add_zero, one_smul]
    · exact add_sub_cancel _ _
    · dsimp only
      rw [smul_smul, show (-2/c.gamma) * (-c.gamma/2) = 1 by field_simp, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def flatOperator (c : Constants) (s : ℕ) : Auxiliary s ≃L[ℝ] Auxiliary s :=
  rotate c (ScalarCompletion s) (VectorField s)

theorem flatOperator_apply (c : Constants) (s : ℕ) (p : Auxiliary s) :
    flatOperator c s p = (((-c.gamma⁻¹) • p.1.1 + (-2/c.gamma) • p.2.1,
      (2*c.gamma) • p.1.2 + p.2.2), (-2/c.gamma) • p.1.1, p.1.2) := rfl

theorem flatOperator_inverse (c : Constants) (s : ℕ) (p : Auxiliary s) :
    (flatOperator c s).symm p = (((-c.gamma/2) • p.2.1, p.2.2),
      (-c.gamma/2) • p.1.1 + (c.gamma/4) • p.2.1, p.1.2 - (2*c.gamma) • p.2.2) := rfl

private theorem scalar_pairing (s : ℕ) (f g : Test) :
    ⟪includeScalar s f, includeScalar s g⟫_ℝ =
      ∑ a : Orders s, ⟪scalarGradient (testDerivatives (List.ofFn a.2) f),
        scalarGradient (testDerivatives (List.ofFn a.2) g)⟫_ℝ := by
  change ⟪scalarJets s f, scalarJets s g⟫_ℝ = _
  rw [PiLp.inner_apply]
  rfl

private theorem vector_pairing (s : ℕ) (f g : Axis → Test) :
    ⟪includeVector s f, includeVector s g⟫_ℝ =
      ∑ a : Orders s, ⟪longGradient (vectorTestD (List.ofFn a.2) f),
        longGradient (vectorTestD (List.ofFn a.2) g)⟫_ℝ := by
  change ⟪vectorJets s f, vectorJets s g⟫_ℝ = _
  rw [PiLp.inner_apply]
  rfl

theorem includeAux_apply (s : ℕ) (a : TestAux) :
    includeAux s a = ((includeScalar s a.1.1, includeVector s a.1.2),
      includeScalar s a.2.1, includeVector s a.2.2) := rfl

theorem differentiate_apply (l : List Axis) (a : TestAux) :
    differentiate l a = ((testDerivatives l a.1.1, vectorTestD l a.1.2),
      testDerivatives l a.2.1, vectorTestD l a.2.2) := rfl

set_option maxHeartbeats 800000 in
theorem flatOperator_test (c : Constants) (s : ℕ) (a b : TestAux) :
    pairing (flatOperator c s (includeAux s a)) (includeAux s b) =
      ∑ i : Orders s, hilbertForm c (differentiate (List.ofFn i.2) a)
        (differentiate (List.ofFn i.2) b) := by
  have hs (r : ℝ) (u v : ScalarCompletion s) : ⟪r • u, v⟫_ℝ = r * ⟪u, v⟫_ℝ :=
    real_inner_smul_left u v r
  have hv (r : ℝ) (u v : VectorField s) : ⟪r • u, v⟫_ℝ = r * ⟪u, v⟫_ℝ :=
    real_inner_smul_left u v r
  simp only [pairing, flatOperator_apply, includeAux_apply, inner_add_left, hs, hv,
    scalar_pairing, vector_pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hilbertForm, differentiate_apply]
  ring

theorem flatOperator_vacuum (c : Constants) {a b : TestAux} (ha : compactAux a)
    (hb : compactAux b) :
    pairing (flatOperator c 0 (includeAux 0 a)) (includeAux 0 b) =
      auxiliaryHessian (Energy.action c 0 0) 0 (testAux a) (testAux b) := by
  rw [flatOperator_test, hessian_eq c ha hb, Finset.sum_eq_single (⟨0, Fin.elim0⟩ : Orders 0)]
  · rfl
  · rintro ⟨n, d⟩ _ hn
    exact (hn (by fin_cases n; congr; exact Subsingleton.elim _ _)).elim
  · simp

end Dirichlet
end QG.Scalar.Geometry
