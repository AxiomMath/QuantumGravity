import QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction

/-! The canonical closed unitary flow of the all-occupation hard shift. -/

noncomputable section
open Filter NormedSpace ContinuousLinearMap Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialGroup BoundedInteraction.Group

open private exponential_hasDerivAt from QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem skew_to_selfAdjoint (X : Op x.H) (hX : X.adjoint = -X) :
    IsSelfAdjoint ((-Complex.I) • X) := by
  change star ((-Complex.I) • X) = (-Complex.I) • X
  rw [star_smul]
  change conj (-Complex.I) • X.adjoint = (-Complex.I) • X
  rw [hX, map_neg, Complex.conj_I, neg_neg, smul_neg, neg_smul]

private theorem skew_mul_I (X : Op x.H) : Complex.I • ((-Complex.I) • X) = X := by
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private theorem skewExponential_deriv_zero (X : Op x.H) (v : x.H.E) :
    HasDerivAt (fun t : ℝ => exp (t • X) v) (X v) 0 := by
  have h := exponential_hasDerivAt ((-Complex.I) • X) v 0
  rw [zero_smul, exp_zero, one_apply_eq_self] at h
  change HasDerivAt (fun s : ℝ => exp (s • (Complex.I • ((-Complex.I) • X))) v)
    ((Complex.I • ((-Complex.I) • X)) v) 0 at h
  simpa only [skew_mul_I] using h

private theorem closure_core_graph_bounded (X : Op x.H) :
    closure {p : x.H.E × x.H.E | p.1 ∈ collisionCore x ∧ p.2 = X p.1} =
      {p | p.2 = X p.1} := by
  have hclosed : IsClosed {p : x.H.E × x.H.E | p.2 = X p.1} :=
    isClosed_eq continuous_snd (X.continuous.comp continuous_fst)
  refine Set.Subset.antisymm (closure_minimal (fun _ hp => hp.2) hclosed) ?_
  rintro ⟨u,v⟩ (rfl : v = X u)
  let F (w : x.H.E) := (w,X w)
  have hF : Continuous F := continuous_id.prodMk X.continuous
  have h : collisionCore x ⊆ F ⁻¹' closure {p : x.H.E × x.H.E | p.1 ∈ collisionCore x ∧ p.2 = X p.1} :=
    fun w hw => subset_closure ⟨hw,rfl⟩
  exact closure_minimal h (isClosed_closure.preimage hF) (dense_collisionCore x u)

private def skewExponentialFlow (X : Op x.H) (hX : X.adjoint = -X) : Flow x where
  run := (exponentialGroup ((-Complex.I) • X) (skew_to_selfAdjoint X hX)).U
  zero v := by rw [exponentialGroup_apply, zero_smul, exp_zero, one_apply_eq_self]
  group s t v := ((exponentialGroup ((-Complex.I) • X) (skew_to_selfAdjoint X hX)).add s t v).symm
  continuous := (exponentialGroup ((-Complex.I) • X) (skew_to_selfAdjoint X hX)).continuous
  core := fun v _ => ⟨X v, by
    simp only [exponentialGroup_apply, skew_mul_I]
    exact skewExponential_deriv_zero X v⟩
  closed := by
    intro u y
    simp only [exponentialGroup_apply, skew_mul_I]
    have he (v z : x.H.E) : HasDerivAt (fun t : ℝ => exp (t • X) v) z 0 ↔ z = X v :=
      ⟨fun h => h.unique (skewExponential_deriv_zero X v), fun h => h ▸ skewExponential_deriv_zero X v⟩
    simp only [he, closure_core_graph_bounded, Set.mem_ofPred_eq]

/-- The all-occupation lower hard-shift flow in the canonical form convention. -/
def hardShiftGatedFlow (hB : 0 < B) (hsmall : B ≤ c.mass/2) : Flow x :=
  skewExponentialFlow (hardShiftGatedSkew hB hsmall) (hardShiftGatedSkew_adjoint hB hsmall)

theorem hardShiftGatedFlow_apply (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (t : ℝ) (u : x.H.E) :
    (hardShiftGatedFlow hB hsmall).run t u = exp (t • hardShiftGatedSkew hB hsmall) u := by
  change (exponentialGroup _ _).U t u = _
  rw [exponentialGroup_apply, skew_mul_I]

theorem hardShiftGatedFlow_entries (hB : 0 < B) (hsmall : B ≤ c.mass/2) :
    (hardShiftGatedFlow (x := x) hB hsmall).entries
      (Canonical.LowerClock.shiftEntry (hardShiftData c hB hsmall)) := by
  intro N D u v y _ _ hu hv hy
  simp only [hardShiftGatedFlow_apply] at hy
  rw [hy.unique (skewExponential_deriv_zero (hardShiftGatedSkew hB hsmall) u)]
  exact hardShiftGatedSkew_entry hB hsmall u v hu hv

end QG.Scalar.Scattering
