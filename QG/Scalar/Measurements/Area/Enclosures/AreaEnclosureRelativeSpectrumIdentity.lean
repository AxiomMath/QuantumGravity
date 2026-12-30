import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeSharedForm
import QG.Spectral.Continuous

/-! The positive operator and its square root are independent of the
spectral realization of the closed relative form. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

variable {K : Hilbert}

private theorem spectralOperator_imp_of_form {A B : Spectrum K}
    (hA : A.nonnegative) (hB : B.nonnegative)
    (hDom : ∀ x, x ∈ B.root.domain ↔ x ∈ A.root.domain)
    (hForm : ∀ x y z, A.form x y z ↔ B.form x y z)
    {x y : K.E} (hx : Graph A.operator x y) : Graph B.operator x y := by
  apply (selfAdjointGraph (B.real id measurable_id) _ _).mpr
  intro u w hu
  have hp : A.form u x ⟪u,y⟫_ℂ :=
    (formOperatorPair hA ((hDom u).mp (operatorToRoot hB hu.choose)) hx).mpr rfl
  obtain ⟨r,s,hr,hs,he⟩ := (hForm _ _ _).mp hp
  have hPair : B.form x u ⟪y,u⟫_ℂ :=
    ⟨s,r,hs,hr,by rw [← inner_conj_symm, he, inner_conj_symm]⟩
  exact ((formOperatorPair hB hs.choose hu).mp hPair).symm

private theorem spectralReal_graph_eq_of_operator {A B : Spectrum K}
    (hEq : ∀ x y, Graph A.operator x y ↔ Graph B.operator x y)
    {f : ℝ → ℝ} (hf : Continuous f) (x y : K.E) :
    Graph (A.mult (fun t => (f t : ℂ))) x y ↔ Graph (B.mult (fun t => (f t : ℂ))) x y := by
  have hInv (z : K.E) : A.bounded (inverseShift id) z = B.bounded (inverseShift id) z := by
    have ha : Graph A.operator (A.bounded (inverseShift id) z)
        (z + Complex.I • A.bounded (inverseShift id) z) :=
      inverseGraph A continuous_id z
    have hb := (graphResolvent B continuous_id _ _).mp ((hEq _ _).mp ha)
    rw [add_sub_cancel_right] at hb
    exact hb.symm
  have ht (z : K.E) : Tendsto (fun _ : ℕ => A.bounded (inverseShift id) z)
      atTop (𝓝 (B.bounded (inverseShift id) z)) := by
    rw [← hInv z]
    exact tendsto_const_nhds
  have hBound (z : K.E) : A.bounded (inverseShift f) z = B.bounded (inverseShift f) z :=
    tendsto_nhds_unique tendsto_const_nhds
      (boundedContinuousLimits (A := fun _ : ℕ => A) (B := B) ht
        (inverseContinuous hf) (inverseBB hf) z)
  rw [graphResolvent A hf, graphResolvent B hf, hBound]

/-- Separate spectral witnesses for equal commutant states give the same
unshifted positive operator and the same positive half-power graph. -/
theorem relativeSpectra_graph_eq_of_equal_state {M : Algebra K}
    (hM : ∀ T ∈ M, T.adjoint ∈ M) {o v w : K.E}
    (A B : Spectrum K) (hA : A.nonnegative) (hB : B.nonnegative)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E)
    (hEq : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ)
    (hDomA : ∀ x, x ∈ A.root.domain ↔ ∃ a, (x,a) ∈ relativePairGraph M o v)
    (hNormA : ∀ x a r, (x,a) ∈ relativePairGraph M o v → Graph A.root x r →
      ‖r‖ ^ 2 = ‖a‖ ^ 2)
    (hDomB : ∀ x, x ∈ B.root.domain ↔ ∃ a, (x,a) ∈ relativePairGraph M o w)
    (hNormB : ∀ x a r, (x,a) ∈ relativePairGraph M o w → Graph B.root x r →
      ‖r‖ ^ 2 = ‖a‖ ^ 2) :
    (∀ x y, Graph A.operator x y ↔ Graph B.operator x y) ∧
      ∀ x r, Graph A.root x r ↔ Graph B.root x r := by
  obtain ⟨hDomA',_,hFormA⟩ := relativePairGraph_transport_positive_form hM A J hEq hDomA hNormA
  obtain ⟨_,_,hFormB⟩ := relativePairGraph_transport_positive_form hM B J
    (fun _ _ => rfl) hDomB hNormB
  have hDom (x : K.E) := (hDomB x).trans (hDomA' x).symm
  have hForm (x y : K.E) (z : ℂ) : A.form x y z ↔ B.form x y z := by
    constructor
    · rintro ⟨r,s,hr,hs,hz⟩
      obtain ⟨a,ha⟩ := (hDomA' x).mp hr.choose
      obtain ⟨b,hb⟩ := (hDomA' y).mp hs.choose
      exact (hFormB x a y b ha hb z).mpr ((hFormA x a y b ha hb z).mp ⟨r,s,hr,hs,hz⟩)
    · rintro ⟨r,s,hr,hs,hz⟩
      obtain ⟨a,ha⟩ := (hDomB x).mp hr.choose
      obtain ⟨b,hb⟩ := (hDomB y).mp hs.choose
      exact (hFormA x a y b ha hb z).mpr ((hFormB x a y b ha hb z).mp ⟨r,s,hr,hs,hz⟩)
  have hOp (x y : K.E) : Graph A.operator x y ↔ Graph B.operator x y :=
    ⟨spectralOperator_imp_of_form hA hB hDom hForm,
      spectralOperator_imp_of_form hB hA (fun _ => (hDom _).symm) (fun _ _ _ => (hForm _ _ _).symm)⟩
  exact ⟨hOp,fun x y => spectralReal_graph_eq_of_operator hOp Real.continuous_sqrt x y⟩

end QG.Scalar.Laboratory.Enlargement
