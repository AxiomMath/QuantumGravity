import QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup
import QG.Boson.Characteristics
import Mathlib.Analysis.Normed.Operator.Extend

/-! The finite-count Stone construction on the algebraic span of number columns.
A grade may contain a full, infinite-dimensional spectator space. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition

set_option autoImplicit false

variable {H : Hilbert}

/-- Extend from one grade and compress on both sides. -/
private theorem stationGradeCompression (D : Submodule ℂ H.E) (A : Module.End ℂ H.E)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v ∈ D, ‖A v‖ ≤ C * ‖v‖)
    (hs : ∀ v ∈ D, ∀ z ∈ D, ⟪A v,z⟫_ℂ = ⟪v,A z⟫_ℂ) :
    ∃ B : Op H, IsSelfAdjoint B ∧ ‖B‖ ≤ C ∧ ∀ v ∈ D, A v ∈ D → B v = A v := by
  let K := D.topologicalClosure
  let : CompleteSpace K := D.isClosed_topologicalClosure.completeSpace_coe
  let e : D →ₗ[ℂ] K := Submodule.inclusion D.le_topologicalClosure
  have he : DenseRange e := by
    apply (denseRange_inclusion_iff (s := (D : Set H.E)) D.le_topologicalClosure).mpr
    rw [Submodule.topologicalClosure_coe]
  let f := A.comp D.subtype
  have hf (v : D) : ‖f v‖ ≤ C * ‖e v‖ := hb v v.property
  let T := f.extendOfNorm e
  have ht (v : D) : T (e v) = A v := LinearMap.extendOfNorm_eq he ⟨C,hf⟩ v
  have hsymm (v z : K) : ⟪T v,(z : H.E)⟫_ℂ = ⟪(v : H.E),T z⟫_ℂ := by
    let g (p : K × K) := ⟪T p.1,(p.2 : H.E)⟫_ℂ
    let h (p : K × K) := ⟪(p.1 : H.E),T p.2⟫_ℂ
    have heq : g = h := by
      apply (he.prodMap he).equalizer (by unfold g; fun_prop) (by unfold h; fun_prop)
      funext ⟨x,y⟩
      change ⟪T (e x),(y : H.E)⟫_ℂ = ⟪(x : H.E),T (e y)⟫_ℂ
      rw [ht,ht]
      exact hs x x.property y y.property
    exact congrFun heq (v,z)
  let P := K.orthogonalProjectionOnto
  let B := K.starProjection.comp (T.comp P)
  refine ⟨B, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_,
    B.opNorm_le_bound hC ?_, ?_⟩
  · intro v z
    change ⟪K.starProjection (T (P v)),z⟫_ℂ = ⟪v,K.starProjection (T (P z))⟫_ℂ
    rw [K.inner_starProjection_left_eq_right, ← K.inner_starProjection_left_eq_right v]
    exact hsymm (P v) (P z)
  · intro v
    exact (K.norm_starProjection_apply_le _).trans
      ((LinearMap.norm_extendOfNorm_apply_le he C hf _).trans
        (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le v) hC))
  · intro v hv hv'
    have hP : P v = e ⟨v,hv⟩ := K.orthogonalProjectionOnto_mem_subspace_eq_self (e ⟨v,hv⟩)
    change K.starProjection (T (P v)) = A v
    rw [hP,ht]
    exact K.starProjection_eq_self_iff.mpr (D.le_topologicalClosure hv')

/-- A symmetric action with one-step propagation and linear growth
has a Stone group realizing every prescribed number-core graph. -/
theorem stationGradedStone (D : ℕ → Submodule ℂ H.E) (A : Module.End ℂ H.E)
    (hm : Monotone D) (hd : Dense (⋃ n, (D n : Set H.E))) {C : ℝ}
    (hg : ∀ n v, v ∈ D n → A v ∈ D (n+1) ∧ ‖A v‖ ≤ C * ((n:ℝ)+1) * ‖v‖)
    (hs : ∀ n v, v ∈ D n → ∀ z ∈ D n, ⟪A v,z⟫_ℂ = ⟪v,A z⟫_ℂ) :
    ∃ (G : Spectrum H) (U : ℝ → Unitary H H), Stone G U ∧
      ∀ n v, v ∈ D n → Graph G.operator v (A v) := by
  let B := max 1 C
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound (n : ℕ) (v : H.E) (hv : v ∈ D n) :
      ‖A v‖ ≤ B * ((n:ℝ)+1) * ‖v‖ :=
    (hg n v hv).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity)) (norm_nonneg v))
  choose F hF hnorm heq using fun n =>
    stationGradeCompression (D n) A (by positivity) (hbound n) (hs n)
  have haction {n N : ℕ} {v : H.E} (h : n+1 ≤ N) (hv : v ∈ D n) : F N v = A v :=
    heq N v (hm (Nat.le_of_succ_le h) hv) (hm h (hg n v hv).1)
  let T : Scattering.FiniteCount.Action H :=
    { core := D
      mono := hm
      dense := hd
      compression := F
      selfAdjoint := hF
      C := B
      C_pos := hB
      norm_le := hnorm
      propagate := fun {N n v} h hv => (haction h hv).symm ▸ (hg n v hv).1
      consistent := fun h hv => (haction h hv).trans (haction le_rfl hv).symm }
  obtain ⟨G,hG⟩ := Boson.stone_exists T.unitaryGroup T.unitaryGroup_add T.unitaryGroup_continuous
  refine ⟨G,T.unitaryGroup,hG,?_⟩
  intro n v hv
  apply (hG.2 _ _).mp
  rw [← haction le_rfl hv]
  exact T.unitaryGroup_hasDerivAt_zero (n := n) hv

end QG.Scalar.Measurements.Stations
