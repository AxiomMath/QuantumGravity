import QG.ScalarModel.WordArray
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Strong Volterra solutions for uniformly bounded operator coefficients. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace QG.Scalar.Scattering.StrongVolterra
open ScalarModel

/-- A strongly continuous operator family with one operator norm bound. -/
structure Coefficient (H : Hilbert) where
  op : ℝ → Op H
  bound : ℝ≥0
  norm_le : ∀ t, ‖op t‖ ≤ bound
  continuous : ∀ v, Continuous fun t => op t v

variable {H : Hilbert}

namespace Coefficient

theorem lipschitz (K : Coefficient H) (t : ℝ) : LipschitzWith K.bound (K.op t) :=
  ContinuousLinearMap.lipschitzWith_of_opNorm_le (K.norm_le t)

theorem continuous_joint (K : Coefficient H) :
    Continuous fun q : ℝ × H.E => K.op q.1 q.2 := by
  simpa only [univ_prod_univ, continuousOn_univ] using
    continuousOn_prod_of_continuousOn_lipschitzOnWith'
      (fun q : ℝ × H.E => K.op q.1 q.2) (s := univ) (t := univ) K.bound
      (fun t _ => (K.lipschitz t).lipschitzOnWith) (fun v _ => (K.continuous v).continuousOn)

theorem continuous_apply (K : Coefficient H) {f : ℝ → H.E} (hf : Continuous f) :
    Continuous fun t => K.op t (f t) :=
  K.continuous_joint.comp (continuous_id.prodMk hf)

/-- The ordered terms, with the integral oriented also at negative times. -/
def term (K : Coefficient H) (v : H.E) : ℕ → ℝ → H.E
  | 0 => fun _ => v
  | n + 1 => fun t => ∫ s in 0..t, K.op s (term K v n s)

theorem continuous_term (K : Coefficient H) (v : H.E) (n : ℕ) :
    Continuous (K.term v n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h := K.continuous_apply ih
    exact continuous_iff_continuousAt.mpr fun t =>
      (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
        h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt

theorem hasDerivAt_term_succ (K : Coefficient H) (v : H.E) (n : ℕ) (t : ℝ) :
    HasDerivAt (K.term v (n+1)) (K.op t (K.term v n t)) t := by
  have h := K.continuous_apply (K.continuous_term v n)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem norm_term_le (K : Coefficient H) (v : H.E) (n : ℕ) (t : ℝ) :
    ‖K.term v n t‖ ≤ ((K.bound : ℝ) * |t|)^n / (n.factorial : ℝ) * ‖v‖ := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    let C := (K.bound : ℝ)
    let b := C * (C^n / (n.factorial : ℝ) * ‖v‖)
    have hb : 0 ≤ b := by dsimp [b,C]; positivity
    let g : ℝ → ℝ := fun s => b * |s|^n
    have hG : Continuous g := continuous_const.mul (continuous_abs.pow n)
    have hF := K.continuous_apply (K.continuous_term v n)
    have hdom (s : ℝ) : ‖K.op s (K.term v n s)‖ ≤ g s := by
      calc
        _ ≤ C * ‖K.term v n s‖ := (K.op s).le_of_opNorm_le (K.norm_le s) _
        _ ≤ C * ((C * |s|)^n / (n.factorial : ℝ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ih s) (by dsimp [C]; positivity)
        _ = g s := by simp only [g, b, mul_pow]; ring
    change ‖∫ s in 0..t, K.op s (K.term v n s)‖ ≤ _
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    refine (integral_mono_ae (hF.norm.intervalIntegrable 0 t).def'
      (hG.intervalIntegrable 0 t).def' (Eventually.of_forall hdom)).trans_eq ?_
    have hpow : (∫ s in Ι (0 : ℝ) t, |s|^n) = |t|^(n+1)/(n+1 : ℝ) := by
      simpa only [sub_zero] using (integral_pow_abs_sub_uIoc (a := 0) (b := t) (n := n))
    rw [show g = (fun s => b * |s|^n) by rfl, integral_const_mul, hpow,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, mul_pow]
    dsimp [b, C]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem summable_term (K : Coefficient H) (v : H.E) (t : ℝ) :
    Summable fun n => K.term v n t :=
  .of_norm_bounded ((Real.summable_pow_div_factorial ((K.bound : ℝ) * |t|)).mul_right ‖v‖)
    fun n => K.norm_term_le v n t

/-- The strong sum of the oriented Volterra series. -/
def solve (K : Coefficient H) (v : H.E) (t : ℝ) : H.E := ∑' n, K.term v n t

theorem solve_zero_time (K : Coefficient H) (v : H.E) : K.solve v 0 = v := by
  rw [solve, (K.summable_term v 0).tsum_eq_zero_add]
  simp [term]

theorem hasDerivAt_solve (K : Coefficient H) (v : H.E) (t : ℝ) :
    HasDerivAt (K.solve v) (K.op t (K.solve v t)) t := by
  let R := |t| + 1
  let u (n : ℕ) := (K.bound : ℝ) * (((K.bound : ℝ) * R)^n / (n.factorial : ℝ) * ‖v‖)
  have hu : Summable u := ((Real.summable_pow_div_factorial ((K.bound : ℝ) * R)).mul_right
    ‖v‖).mul_left _
  have hR : 0 < R := by dsimp [R]; positivity
  have hpos : -R < t := by dsimp [R]; linarith [neg_abs_le t]
  have hneg : t < R := by dsimp [R]; linarith [le_abs_self t]
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (-R) R) :
      ‖K.op s (K.term v n s)‖ ≤ u n := by
    have habs : |s| ≤ R := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    refine ((K.op s).le_of_opNorm_le (K.norm_le s) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (K.norm_term_le v n s) K.bound.coe_nonneg).trans ?_
    unfold u
    gcongr
  have htail : Summable fun n => K.term v (n+1) (0 : ℝ) := by
    simp [term]
  have hdiff := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected
    (fun n s _ => K.hasDerivAt_term_succ v n s) hbound
    (show (0 : ℝ) ∈ Ioo (-R) R from ⟨by linarith, hR⟩) htail
    (show t ∈ Ioo (-R) R from ⟨hpos, hneg⟩)
  have heq : K.solve v = fun s => v + ∑' n, K.term v (n+1) s := by
    funext s
    exact (K.summable_term v s).tsum_eq_zero_add
  have hsum : K.op t (K.solve v t) = ∑' n, K.op t (K.term v n t) :=
    (K.op t).map_tsum (K.summable_term v t)
  rw [hsum, heq]
  exact hdiff.const_add v

theorem continuous_solve (K : Coefficient H) (v : H.E) : Continuous (K.solve v) :=
  continuous_iff_continuousAt.mpr fun t => (K.hasDerivAt_solve v t).continuousAt

/-- Uniqueness is valid on the whole real line, with initial time arbitrary. -/
theorem solution_unique (K : Coefficient H) {f g : ℝ → H.E} {t₀ : ℝ}
    (hf : ∀ t, HasDerivAt f (K.op t (f t)) t)
    (hg : ∀ t, HasDerivAt g (K.op t (g t)) t) (h₀ : f t₀ = g t₀) : f = g :=
  ODE_solution_unique_univ (s := fun _ => univ)
    (fun t => (K.lipschitz t).lipschitzOnWith)
    (fun t => ⟨hf t, trivial⟩) (fun t => ⟨hg t, trivial⟩) h₀

theorem solve_add (K : Coefficient H) (u v : H.E) (t : ℝ) :
    K.solve (u + v) t = K.solve u t + K.solve v t := by
  apply congrFun (K.solution_unique (t₀ := 0) (K.hasDerivAt_solve (u + v)) _ _) t
  · intro s
    change HasDerivAt (K.solve u + K.solve v) _ s
    rw [map_add]
    exact (K.hasDerivAt_solve u s).add (K.hasDerivAt_solve v s)
  · simp only [solve_zero_time]

theorem solve_smul (K : Coefficient H) (z : ℂ) (v : H.E) (t : ℝ) :
    K.solve (z • v) t = z • K.solve v t := by
  apply congrFun (K.solution_unique (t₀ := 0) (K.hasDerivAt_solve (z • v)) _ _) t
  · intro s
    change HasDerivAt (z • K.solve v) _ s
    rw [map_smul]
    exact (K.hasDerivAt_solve v s).const_smul z
  · simp only [solve_zero_time]


/-- The strong solution satisfies the oriented integral equation. -/
theorem solve_eq_add_integral (K : Coefficient H) (v : H.E) (t : ℝ) :
    K.solve v t = v + ∫ s in 0..t, K.op s (K.solve v s) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => K.hasDerivAt_solve v s) ((K.continuous_apply (K.continuous_solve v)).intervalIntegrable 0 t),
    K.solve_zero_time, add_sub_cancel]

/-- Pointwise agreement on an invariant closed subspace propagates through
every term and its strong sum. -/
theorem solve_agrees (K L : Coefficient H) (V : Submodule ℂ H.E)
    (hV : IsClosed (V : Set H.E))
    (hK : ∀ t w, w ∈ V → K.op t w ∈ V)
    (hKL : ∀ t w, w ∈ V → K.op t w = L.op t w)
    {v : H.E} (hv : v ∈ V) (t : ℝ) :
    K.solve v t ∈ V ∧ K.solve v t = L.solve v t := by
  let : CompleteSpace V := hV.completeSpace_coe
  have hterms (n : ℕ) (r : ℝ) : K.term v n r ∈ V ∧ K.term v n r = L.term v n r := by
    induction n generalizing r with
    | zero => exact ⟨hv, rfl⟩
    | succ n ih =>
      change (∫ s in 0..r, K.op s (K.term v n s)) ∈ V ∧
        (∫ s in 0..r, K.op s (K.term v n s)) = ∫ s in 0..r, L.op s (L.term v n s)
      refine ⟨V.starProjection_eq_self_iff.mp ?_, intervalIntegral.integral_congr ?_⟩
      · rw [← V.starProjection.intervalIntegral_comp_comm
          ((K.continuous_apply (K.continuous_term v n)).intervalIntegrable 0 r)]
        apply intervalIntegral.integral_congr
        intro s _
        exact V.starProjection_eq_self_iff.mpr (hK s _ (ih s).1)
      · intro s _
        change K.op s (K.term v n s) = L.op s (L.term v n s)
        rw [hKL s _ (ih s).1, (ih s).2]
  refine ⟨hV.mem_of_tendsto (K.summable_term v t).hasSum
    (Eventually.of_forall fun _ => V.sum_mem fun n _ => (hterms n t).1), ?_⟩
  exact (K.summable_term v t).hasSum.unique ((L.summable_term v t).hasSum.congr_fun
    (fun n => (hterms n t).2))

end Coefficient
end QG.Scalar.Scattering.StrongVolterra
