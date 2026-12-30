import QG.Scalar.Fields.Reconstruction.CausalCone

/-! A causal connection stays between the two endpoint dates. -/

open Set
open scoped ContDiff

namespace QG.Scalar.Fields
open ScalarModel

private theorem causalTime_monotone {f : ℝ → Four} (hf : ContDiff ℝ 1 f)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (deriv f t).1) :
    MonotoneOn (fun t => (f t).1) (Icc (0 : ℝ) 1) := by
  have hd (t : ℝ) : HasDerivAt (fun s => (f s).1) (deriv f t).1 t :=
    ((hf.differentiable one_ne_zero t).hasDerivAt).fst
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (continuous_fst.comp hf.continuous).continuousOn (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
  exact fun t ht => (hd t).deriv ▸ h t (interior_subset ht)

theorem causalPiece_time_le {g : Metric4} {I : Set ℝ} {p q : Four}
    (h : causalPiece g I p q) : p.1 ≤ q.1 := by
  obtain ⟨f,h₀,h₁,hf,hc⟩ := h
  have ht := causalTime_monotone hf (fun t ht => (hc t ht).2.1)
  simpa only [h₀,h₁] using ht (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) zero_le_one

theorem reaches_time_le {g : Metric4} {I : Set ℝ} {p q : Four}
    (h : Reaches g I p q) : p.1 ≤ q.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (causalPiece_time_le h)

private theorem causalPiece_Icc_of_endpoints {g : Metric4} {I : Set ℝ} {p q : Four}
    {a b : ℝ} (h : causalPiece g I p q) (hp : p.1 ∈ Icc a b) (hq : q.1 ∈ Icc a b) :
    causalPiece g (Icc a b) p q := by
  obtain ⟨f,h₀,h₁,hf,hc⟩ := h
  have ht := causalTime_monotone hf (fun t ht => (hc t ht).2.1)
  refine ⟨f,h₀,h₁,hf,fun t h => ⟨⟨?_,?_⟩,(hc t h).2⟩⟩
  · have hl := ht (show (0 : ℝ) ∈ Icc 0 1 by norm_num) h h.1
    exact hp.1.trans (by simpa only [h₀] using hl)
  · have hu := ht h (show (1 : ℝ) ∈ Icc 0 1 by norm_num) h.2
    exact (show (f t).1 ≤ q.1 by simpa only [h₁] using hu).trans hq.2

/-- A causal chain can be restricted to any closed date strip containing both endpoints,
with the same curve pieces. -/
theorem reaches_Icc_of_endpoints {g : Metric4} {I : Set ℝ} {p q : Four}
    {a b : ℝ} (h : Reaches g I p q) (hp : p.1 ∈ Icc a b) (hq : q.1 ∈ Icc a b) :
    Reaches g (Icc a b) p q := by
  revert hq
  induction h with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @tail r q hpr hrq ih =>
    intro hq
    have hr : r.1 ∈ Icc a b := ⟨hp.1.trans (reaches_time_le hpr),
      (causalPiece_time_le hrq).trans hq.2⟩
    exact (ih hr).tail (causalPiece_Icc_of_endpoints hrq hr hq)

end QG.Scalar.Fields
