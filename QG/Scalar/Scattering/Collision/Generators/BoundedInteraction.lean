import QG.Scalar.Scattering.Collision.Generators.StrongVolterra
import QG.Boson.Characteristics
import QG.ScalarModel.Realization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Unitary evolutions for a bounded self-adjoint perturbation. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace NNReal Interval ComplexConjugate

namespace QG.Scalar.Scattering.BoundedInteraction
open ScalarModel StrongVolterra

variable {H : Hilbert}

/-- A strongly continuous unitary group, with its law oriented by composition. -/
structure Group (H : Hilbert) where
  U : ℝ → Unitary H H
  add : ∀ s t v, U s (U t v) = U (s + t) v
  continuous : ∀ v, Continuous fun t => U t v

namespace Group

theorem zero (G : Group H) (v : H.E) : G.U 0 v = v :=
  (G.U 0).injective (by simpa only [add_zero] using G.add 0 0 v)

theorem neg_apply (G : Group H) (t : ℝ) (v : H.E) : G.U (-t) (G.U t v) = v := by
  rw [G.add, neg_add_cancel, G.zero]

theorem continuous_joint (G : Group H) : Continuous fun q : ℝ × H.E => G.U q.1 q.2 := by
  simpa only [univ_prod_univ, continuousOn_univ] using
    continuousOn_prod_of_continuousOn_lipschitzOnWith'
      (fun q : ℝ × H.E => G.U q.1 q.2) (s := univ) (t := univ) 1
      (fun t _ => (G.U t).isometry.lipschitzWith.lipschitzOnWith)
      (fun v _ => (G.continuous v).continuousOn)

private theorem coefficient_bound (G : Group H) (B : Op H) (t : ℝ) :
    ‖(unitaryOp (G.U (-t))).comp ((Complex.I • B).comp (unitaryOp (G.U t)))‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖G.U (-t) (Complex.I • B (G.U t v))‖ ≤ _
  rw [(G.U (-t)).norm_map, norm_smul, Complex.norm_I, one_mul, ← (G.U t).norm_map v]
  exact B.le_opNorm _

/-- Interaction-picture coefficient for the positive Stone sign. -/
def coefficient (G : Group H) (B : Op H) : Coefficient H where
  op t := (unitaryOp (G.U (-t))).comp ((Complex.I • B).comp (unitaryOp (G.U t)))
  bound := ‖B‖₊
  norm_le := G.coefficient_bound B
  continuous v := G.continuous_joint.comp (continuous_neg.prodMk
    (continuous_const.smul (B.continuous.comp (G.continuous v))))

theorem coefficient_apply (G : Group H) (B : Op H) (t : ℝ) (v : H.E) :
    (G.coefficient B).op t v = G.U (-t) (Complex.I • B (G.U t v)) := rfl

private theorem coefficient_shift (G : Group H) (B : Op H) (s t : ℝ) (v : H.E) :
    (G.coefficient B).op t (G.U s v) = G.U s ((G.coefficient B).op (s + t) v) := by
  simp only [coefficient_apply, G.add, add_comm t s, show s + -(s + t) = -t by ring]

private theorem coefficient_realInner (G : Group H) {B : Op H} (hB : IsSelfAdjoint B)
    (t : ℝ) (v : H.E) : (Inner.rclikeToReal ℂ H.E).inner v ((G.coefficient B).op t v) = 0 := by
  let w := G.U t v
  have h : ⟪w, B w⟫_ℂ = ⟪B w, w⟫_ℂ := by
    rw [← B.adjoint_inner_right, hB.adjoint_eq]
  have him : (⟪w, B w⟫_ℂ : ℂ).im = 0 := by
    have he := congrArg Complex.im (h.trans (inner_conj_symm (B w) w).symm)
    rw [Complex.conj_im] at he
    linarith
  rw [real_inner_eq_re_inner ℂ, coefficient_apply, ← (G.U t).inner_map_map,
    G.add, add_neg_cancel, G.zero, inner_smul_right]
  change (Complex.I * ⟪w, B w⟫_ℂ).re = 0
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, him, sub_zero]

/-- Multiplying the Volterra solution by the free motion yields the
perturbed orbit. -/
def orbit (G : Group H) (B : Op H) (t : ℝ) (v : H.E) : H.E :=
  G.U t ((G.coefficient B).solve v t)

theorem orbit_zero (G : Group H) (B : Op H) (v : H.E) : G.orbit B 0 v = v := by
  rw [orbit, Coefficient.solve_zero_time, G.zero]

theorem orbit_continuous (G : Group H) (B : Op H) (v : H.E) :
    Continuous fun t => G.orbit B t v :=
  G.continuous_joint.comp (continuous_id.prodMk ((G.coefficient B).continuous_solve v))

theorem orbit_add (G : Group H) (B : Op H) (t s : ℝ) (v : H.E) :
    G.orbit B t (G.orbit B s v) = G.orbit B (t + s) v := by
  let K := G.coefficient B
  have hshift : K.solve (G.orbit B s v) = fun t => G.U s (K.solve v (s+t)) := by
    apply K.solution_unique (t₀ := 0) (K.hasDerivAt_solve (G.orbit B s v))
    · intro r
      have hd := ((unitaryOp (G.U s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r
        ((K.hasDerivAt_solve v (s+r)).comp_const_add s r)
      change HasDerivAt (fun t => G.U s (K.solve v (s+t)))
        (G.U s (K.op (s+r) (K.solve v (s+r)))) r at hd
      change HasDerivAt (fun t => G.U s (K.solve v (s+t)))
        ((G.coefficient B).op r (G.U s (K.solve v (s+r)))) r
      rw [G.coefficient_shift]
      exact hd
    · rw [K.solve_zero_time, add_zero]
      rfl
  change G.U t (K.solve (G.orbit B s v) t) = G.U (t+s) (K.solve v (t+s))
  rw [hshift, G.add, add_comm s t]

theorem orbit_norm (G : Group H) {B : Op H} (hB : IsSelfAdjoint B) (t : ℝ) (v : H.E) :
    ‖G.orbit B t v‖ = ‖v‖ := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ H.E
  let K := G.coefficient B
  have h (r : ℝ) : HasDerivAt (fun s => ‖K.solve v s‖ ^ 2) 0 r := by
    have hd := (K.hasDerivAt_solve v r).norm_sq
    change HasDerivAt _ (2 * inner ℝ (K.solve v r) ((G.coefficient B).op r (K.solve v r))) r at hd
    simpa only [G.coefficient_realInner hB, mul_zero] using hd
  have he := is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt)
    (fun r => (h r).deriv) t 0
  rw [K.solve_zero_time] at he
  change ‖G.U t (K.solve v t)‖ = _
  rw [(G.U t).norm_map]
  nlinarith [norm_nonneg (K.solve v t), norm_nonneg v]

private def orbitIsometry (G : Group H) (B : Op H) (hB : IsSelfAdjoint B)
    (t : ℝ) : Iso H H where
  toFun := G.orbit B t
  map_add' u v := by rw [orbit, Coefficient.solve_add, map_add]; rfl
  map_smul' a v := by
    change G.orbit B t (a • v) = a • G.orbit B t v
    simp only [orbit, Coefficient.solve_smul, map_smul]
  norm_map' := G.orbit_norm hB t

/-- The bounded perturbation generates a strongly continuous unitary group. -/
def perturb (G : Group H) (B : Op H) (hB : IsSelfAdjoint B) : Group H where
  U t := LinearIsometryEquiv.ofSurjective (G.orbitIsometry B hB t) fun v =>
    ⟨G.orbit B (-t) v, by change G.orbit B t (G.orbit B (-t) v) = v
                          rw [G.orbit_add, add_neg_cancel, G.orbit_zero]⟩
  add := G.orbit_add B
  continuous := G.orbit_continuous B

theorem perturb_apply (G : Group H) (B : Op H) (hB : IsSelfAdjoint B) (t : ℝ) (v : H.E) :
    (G.perturb B hB).U t v = G.orbit B t v := rfl

/-- The strong Duhamel formula holds for signed times. -/
theorem orbit_duhamel (G : Group H) (B : Op H) (t : ℝ) (v : H.E) :
    G.orbit B t v = G.U t v + ∫ s in 0..t, G.U (t-s) (Complex.I • B (G.orbit B s v)) := by
  let K := G.coefficient B
  change G.U t (K.solve v t) = _
  rw [K.solve_eq_add_integral v t, map_add]
  congr 1
  change unitaryOp (G.U t) (∫ s in 0..t, K.op s (K.solve v s)) = _
  rw [← (unitaryOp (G.U t)).intervalIntegral_comp_comm
    ((K.continuous_apply (K.continuous_solve v)).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s _
  change G.U t ((G.coefficient B).op s (K.solve v s)) =
    G.U (t-s) (Complex.I • B (G.orbit B s v))
  rw [G.coefficient_apply, G.add, sub_eq_add_neg]
  rfl

private theorem correction_hasDerivAt_zero (G : Group H) (B : Op H) (v : H.E) :
    HasDerivAt (fun t => G.U t ((G.coefficient B).solve v t - v)) (Complex.I • B v) 0 := by
  let K := G.coefficient B
  have hd := (K.hasDerivAt_solve v 0).tendsto_slope_zero
  have hK : K.op 0 (K.solve v 0) = Complex.I • B v := by
    rw [K.solve_zero_time]
    change (G.coefficient B).op 0 v = _
    rw [G.coefficient_apply, neg_zero, G.zero, G.zero]
  rw [hK] at hd
  simp only [zero_add, K.solve_zero_time] at hd
  have htime : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := (G.continuous_joint.tendsto (0, Complex.I • B v)).comp (htime.prodMk_nhds hd)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  change Tendsto (fun t : ℝ => t⁻¹ • (G.U t (K.solve v t - v) - G.U 0 (K.solve v 0 - v)))
    (𝓝[≠] 0) (𝓝 (Complex.I • B v))
  have hsmul (t : ℝ) (w : H.E) : G.U t (t⁻¹ • w) = t⁻¹ • G.U t w :=
    ((unitaryOp (G.U t)).restrictScalars ℝ).map_smul t⁻¹ w
  simpa only [Function.comp_def, K.solve_zero_time, sub_self, map_zero, sub_zero, G.zero, hsmul] using h

/-- A bounded perturbation changes the strong derivative by exactly the
bounded term. This equivalence gives both directions of the domain statement. -/
theorem orbit_hasDerivAt_zero_iff (G : Group H) (B : Op H) (v w : H.E) :
    HasDerivAt (fun t => G.orbit B t v) (Complex.I • w) 0 ↔
      HasDerivAt (fun t => G.U t v) (Complex.I • (w - B v)) 0 := by
  have hc := G.correction_hasDerivAt_zero B v
  constructor
  · intro h
    have hd := h.sub hc
    change HasDerivAt (fun t => G.orbit B t v - G.U t ((G.coefficient B).solve v t - v)) _ 0 at hd
    simpa only [orbit, map_sub, sub_sub_cancel, smul_sub] using hd
  · intro h
    have hd := h.add hc
    change HasDerivAt (fun t => G.U t v + G.U t ((G.coefficient B).solve v t - v)) _ 0 at hd
    have he (t : ℝ) : v + ((G.coefficient B).solve v t - v) = (G.coefficient B).solve v t := by
      abel
    simpa only [orbit, ← map_add, he, ← smul_add, sub_add_cancel] using hd

/-- The bounded perturbation has the graph of the unperturbed Stone generator
plus the bounded operator on its original domain. -/
theorem exists_perturbedSpectrum (G : Group H) {A : Spectrum H} (hA : Stone A G.U)
    {B : Op H} (hB : IsSelfAdjoint B) :
    ∃ S : Spectrum H, Stone S (G.perturb B hB).U ∧
      ∀ v w, Graph S.operator v w ↔ Graph A.operator v (w - B v) := by
  let V := G.perturb B hB
  obtain ⟨S, hS⟩ := Boson.stone_exists V.U V.add V.continuous
  exact ⟨S, hS, fun v w => (hS.2 v w).symm.trans
    ((G.orbit_hasDerivAt_zero_iff B v w).trans (hA.2 v (w - B v)))⟩

/-- The perturbations preserve exact agreement on invariant closed subspaces. -/
theorem orbit_agrees (G G' : Group H) (B B' : Op H) (V : Submodule ℂ H.E)
    (hV : IsClosed (V : Set H.E))
    (hG : ∀ t v, v ∈ V → G.U t v ∈ V)
    (hGG : ∀ t v, v ∈ V → G.U t v = G'.U t v)
    (hB : ∀ v, v ∈ V → B v ∈ V)
    (hBB : ∀ v, v ∈ V → B v = B' v)
    {v : H.E} (hv : v ∈ V) (t : ℝ) :
    G.orbit B t v ∈ V ∧ G.orbit B t v = G'.orbit B' t v := by
  have hk (r : ℝ) (w : H.E) (hw : w ∈ V) : (G.coefficient B).op r w ∈ V := by
    rw [G.coefficient_apply]
    exact hG _ _ (V.smul_mem _ (hB _ (hG _ _ hw)))
  have he (r : ℝ) (w : H.E) (hw : w ∈ V) :
      (G.coefficient B).op r w = (G'.coefficient B').op r w := by
    rw [G.coefficient_apply, G'.coefficient_apply, hGG (-r) _ (V.smul_mem _ (hB _ (hG _ _ hw))),
      hBB _ (hG _ _ hw), hGG r _ hw]
  have h := (G.coefficient B).solve_agrees (G'.coefficient B') V hV hk he hv t
  exact ⟨hG t _ h.1, (hGG t _ h.1).trans (congrArg (G'.U t) h.2)⟩

end Group

end QG.Scalar.Scattering.BoundedInteraction
