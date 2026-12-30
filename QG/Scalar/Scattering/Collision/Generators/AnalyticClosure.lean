import QG.Scalar.Scattering.Collision.Generators.AnalyticRange
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.Module

/-! Essential self-adjointness from dense shifted ranges. -/

noncomputable section
open Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem adjoint_closure_eq (T : H →ₗ.[ℂ] H) (hD : Dense (T.domain : Set H))
    (hc : T.IsClosable) : T.closure.adjoint = T.adjoint := by
  have hd : Dense (T.closure.domain : Set H) := hD.mono T.le_closure.1
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, LinearPMap.adjoint_graph_eq_graph_adjoint hD,
    ← hc.graph_closure_eq_closure_graph]
  ext p
  simp only [Submodule.mem_adjoint_iff]
  constructor
  · exact fun h a b hab => h a b (T.graph.le_topologicalClosure hab)
  · intro h a b hab
    have hclosed : IsClosed {q : H × H | ⟪q.2,p.1⟫_ℂ - ⟪q.1,p.2⟫_ℂ = 0} :=
      isClosed_eq ((continuous_snd.inner continuous_const).sub
        (continuous_fst.inner continuous_const)) continuous_const
    exact closure_minimal (fun q hq => h q.1 q.2 hq) hclosed hab

/-- The closure of a densely defined symmetric operator is self-adjoint if
both of its imaginary unit shifts have dense ranges. -/
theorem isSelfAdjoint_closure_of_dense_imaginary_shifts (T : H →ₗ.[ℂ] H)
    (hD : Dense (T.domain : Set H)) (hT : T.IsFormalAdjoint T)
    (hr : ∀ b : ℂ, b = Complex.I ∨ b = -Complex.I →
      DenseRange (fun x : T.domain => T x + b • (x : H))) : IsSelfAdjoint T.closure := by
  have hle := hT.le_adjoint hD
  have hclosed := LinearPMap.adjoint_isClosed hD
  have hc := hclosed.isClosable.leIsClosable hle
  have hG : T.closure.graph ≤ T.adjoint.graph := by
    rw [← hc.graph_closure_eq_closure_graph]
    exact T.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le hle) hclosed
  have hrev : T.adjoint.graph ≤ T.closure.graph := by
    let e := WithLp.linearEquiv 2 ℂ (H × H)
    let K := T.closure.graph.comap e.toLinearMap
    have hKClosed : IsClosed (K : Set (WithLp 2 (H × H))) :=
      hc.closure_isClosed.preimage (WithLp.prod_continuous_ofLp 2 H H)
    let _ : CompleteSpace K := hKClosed.completeSpace_coe
    intro p hp
    let q := e.symm p
    let k := K.starProjection q
    let v := q - k
    let r := e v
    have hk : e k ∈ T.closure.graph := K.starProjection_apply_mem q
    have hv : v ∈ Kᗮ := K.sub_starProjection_mem_orthogonal q
    have hrAdj : r ∈ T.adjoint.graph := by
      change e (q - k) ∈ T.adjoint.graph
      rw [map_sub, e.apply_symm_apply]
      exact T.adjoint.graph.sub_mem hp (hG hk)
    have hp₁ (x : T.domain) : ⟪T x,r.1⟫_ℂ = ⟪(x : H),r.2⟫_ℂ := by
      rw [LinearPMap.adjoint_graph_eq_graph_adjoint hD] at hrAdj
      exact sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ r).1 hrAdj _ _ (T.mem_graph x))
    have hp₂ (x : T.domain) : ⟪(x : H),r.1⟫_ℂ + ⟪T x,r.2⟫_ℂ = 0 := by
      have hx : e.symm ((x : H), T x) ∈ K := by
        change e (e.symm ((x : H), T x)) ∈ T.closure.graph
        rw [e.apply_symm_apply]
        exact LinearPMap.le_graph_of_le T.le_closure (T.mem_graph x)
      have h := Submodule.inner_right_of_mem_orthogonal hx hv
      rw [WithLp.prod_inner_apply] at h
      exact h
    have hker (b : ℂ) (hb : b = Complex.I ∨ b = -Complex.I) : r.1 - b • r.2 = 0 := by
      have hconj : conj b = -b := by rcases hb with rfl | rfl <;> simp
      have hsq : b * b = -1 := by rcases hb with rfl | rfl <;> simp [← pow_two, Complex.I_sq]
      apply (hr b hb).eq_zero_of_inner_right ℂ
      intro x
      simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, hconj, hp₁]
      calc
        _ = (1 + b * b) * ⟪(x : H),r.2⟫_ℂ - b * (⟪(x : H),r.1⟫_ℂ + ⟪T x,r.2⟫_ℂ) := by ring
        _ = 0 := by rw [hsq, hp₂]; simp
    have hrsnd : r.2 = 0 := by
      have he : (2 * Complex.I) • r.2 = 0 := calc
        _ = (r.1 - (-Complex.I) • r.2) - (r.1 - Complex.I • r.2) := by module
        _ = _ := by rw [hker _ (Or.inr rfl), hker _ (Or.inl rfl), sub_self]
      exact (smul_eq_zero.1 he).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hrfst : r.1 = 0 := by simpa only [hrsnd, smul_zero, sub_zero] using hker _ (Or.inl rfl)
    have hrzero : r = 0 := Prod.ext hrfst hrsnd
    have hqk : q = k := sub_eq_zero.mp (e.injective (hrzero.trans e.map_zero.symm))
    simpa only [← hqk, q, e.apply_symm_apply] using hk
  have heq : T.adjoint = T.closure := LinearPMap.eq_of_eq_graph (le_antisymm hrev hG)
  exact LinearPMap.isSelfAdjoint_def.mpr ((adjoint_closure_eq T hD hc).trans heq)

/-- A common analytic radius on a dense invariant symmetric core gives
essential self-adjointness of its partial operator. -/
theorem isSelfAdjoint_closure_of_analytic_core {D : Submodule ℂ H} (A : D →ₗ[ℂ] D) (hD : Dense (D : Set H))
    (hA : ∀ x y : D, ⟪(A x : H), (y : H)⟫_ℂ = ⟪(x : H), (A y : H)⟫_ℂ)
    {R : ℝ} (hR : 0 < R)
    (hseries : ∀ (x : D) (z : ℂ), ‖z‖ < R →
      Summable fun n => ‖(z ^ n / (n.factorial : ℂ)) • ((A ^ n) x : H)‖) :
    IsSelfAdjoint (LinearPMap.mk D (D.subtype.comp A)).closure :=
  isSelfAdjoint_closure_of_dense_imaginary_shifts _ hD hA
    (dense_range_imaginary_shifts_of_analytic_core A hD hA hR hseries)

end QG.Scalar.Scattering
