import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits

/-! Algebra and exponentials of bounded operators with a common field action. -/

noncomputable section

open Filter NormedSpace ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering

set_option autoImplicit false

/-- The comparison acts on the field families, and the difference tends
to zero on each original family at the specified end. -/
def CommonAction {H : Hilbert} (out : Bool) (P : Submodule ℂ (ℝ → H.E))
    (T U : Op H) : Prop :=
  FieldAction out P P U ∧ ∀ u ∈ P, Tendsto (fun t => T (u t) - U (u t)) (times out) (𝓝 0)

variable {H : Hilbert} {out : Bool} {P : Submodule ℂ (ℝ → H.E)} {T U T' U' : Op H}

private theorem fieldClose_bot_iff {u : ℝ → H.E} :
    u ∈ fieldClose out (⊥ : Submodule ℂ (ℝ → H.E)) ↔ Tendsto u (times out) (𝓝 0) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨v, hv, he⟩ := h (ε / 2) (half_pos hε)
    have hv₀ : v = 0 := by simpa using hv
    subst v
    filter_upwards [he] with t ht
    rw [dist_zero_right]
    exact (by simpa only [Pi.zero_apply, sub_zero] using ht : ‖u t‖ ≤ ε / 2).trans_lt (half_lt_self hε)
  · exact fieldClose_zero _

private theorem commonAction_iff :
    CommonAction out P T U ↔ FieldAction out P P U ∧ FieldAction out P ⊥ (T - U) := by
  constructor
  · intro h
    exact ⟨h.1, fun u hu => fieldClose_bot_iff.mpr (h.2 u hu)⟩
  · intro h
    exact ⟨h.1, fun u hu => fieldClose_bot_iff.mp (h.2 u hu)⟩

theorem CommonAction.one (out : Bool) (P : Submodule ℂ (ℝ → H.E)) :
    CommonAction out P (1 : Op H) 1 := by
  refine ⟨FieldAction.one out P, ?_⟩
  intro u _
  simpa only [sub_self] using (tendsto_const_nhds (x := (0 : H.E)) (f := times out))

theorem CommonAction.mul (h : CommonAction out P T U) (h' : CommonAction out P T' U') :
    CommonAction out P (T * T') (U * U') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  intro u hu
  have hDefect := (commonAction_iff.mp h).2
  have hRight := fieldClose_bot_iff.mp (hDefect.close (h'.1 u hu))
  have hLeft := (T.continuous.tendsto 0).comp (h'.2 u hu)
  have hSum := hLeft.add hRight
  rw [map_zero, zero_add] at hSum
  refine hSum.congr fun t => ?_
  change T (T' (u t) - U' (u t)) + (T - U) (U' (u t)) =
    T (T' (u t)) - U (U' (u t))
  rw [map_sub, sub_apply, sub_add_sub_cancel]

theorem CommonAction.add (h : CommonAction out P T U) (h' : CommonAction out P T' U') :
    CommonAction out P (T + T') (U + U') := by
  apply commonAction_iff.mpr
  refine ⟨h.1.add h'.1, ?_⟩
  rw [show T + T' - (U + U') = (T - U) + (T' - U') by abel]
  exact (commonAction_iff.mp h).2.add (commonAction_iff.mp h').2

theorem CommonAction.smul (h : CommonAction out P T U) (z : ℂ) :
    CommonAction out P (z • T) (z • U) := by
  apply commonAction_iff.mpr
  refine ⟨h.1.smul z, ?_⟩
  rw [← smul_sub]
  exact (commonAction_iff.mp h).2.smul z

theorem CommonAction.sum {ι : Type*} (s : Finset ι) (A B : ι → Op H)
    (h : ∀ i ∈ s, CommonAction out P (A i) (B i)) :
    CommonAction out P (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  apply commonAction_iff.mpr
  refine ⟨FieldAction.sum s B (fun i hi => (h i hi).1), ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact FieldAction.sum s (fun i => A i - B i) (fun i hi => (commonAction_iff.mp (h i hi)).2)

private theorem fieldAction_normLimit {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → Op H} {B : Op H} {R : Submodule ℂ (ℝ → H.E)}
    (h : Tendsto A l (𝓝 B)) (ha : ∀ i, FieldAction out P R (A i))
    (hBound : ∀ u ∈ P, ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C) :
    FieldAction out P R B := by
  intro u hu
  obtain ⟨C, hC⟩ := hBound u hu
  apply fieldClose_approx
  intro ε hε
  have hNear := (tendsto_iff_dist_tendsto_zero.mp h).mul_const C
  rw [zero_mul] at hNear
  obtain ⟨i, hi⟩ := (hNear.eventually (gt_mem_nhds hε)).exists
  refine ⟨_, ha i u hu, Eventually.of_forall fun t => ?_⟩
  rw [dist_comm, dist_eq_norm] at hi
  rw [← sub_apply]
  exact ((B - A i).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hC t)
    (norm_nonneg _)).trans hi.le)

/-- Simultaneous operator-norm limits preserve common action on uniformly
bounded input families. -/
theorem CommonAction.normLimit {ι : Type*} {l : Filter ι} [l.NeBot] {A B : ι → Op H}
    (hT : Tendsto A l (𝓝 T)) (hU : Tendsto B l (𝓝 U))
    (h : ∀ i, CommonAction out P (A i) (B i))
    (hBound : ∀ u ∈ P, ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C) :
    CommonAction out P T U :=
  commonAction_iff.mpr
    ⟨fieldAction_normLimit hU (fun i => (h i).1) hBound,
      fieldAction_normLimit (hT.sub hU) (fun i => (commonAction_iff.mp (h i)).2) hBound⟩

private theorem commonAction_pow (h : CommonAction out P T U) (n : ℕ) :
    CommonAction out P (T ^ n) (U ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using CommonAction.one out P
  | succ n ih => simpa only [pow_succ] using ih.mul h

private local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op H)

/-- The two bounded exponentials retain common action on the same families. -/
theorem CommonAction.exp (h : CommonAction out P T U)
    (hBound : ∀ u ∈ P, ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C) :
    CommonAction out P (NormedSpace.exp T) (NormedSpace.exp U) := by
  apply CommonAction.normLimit (exp_series_hasSum_exp' (𝕂 := ℂ) T)
    (exp_series_hasSum_exp' (𝕂 := ℂ) U) _ hBound
  intro s
  exact CommonAction.sum s _ _ fun n _ => (commonAction_pow h n).smul ((n.factorial : ℂ)⁻¹)

end QG.Scalar.Integration.RegisteredSplitting
