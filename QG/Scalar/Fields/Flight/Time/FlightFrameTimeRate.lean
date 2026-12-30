import QG.Scalar.Geometry.Flow.SignedParameterIntegral

noncomputable section

namespace QG.Scalar.Fields

open Set MeasureTheory
open scoped ContDiff Topology

set_option autoImplicit false

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FlightFrameTimeRate (K : Set E) (q : Ξ → E) (l : Ξ → ℝ) (b : ℝ)
    (n : ℕ) (u : Ξ → ℝ → ℂ) : Prop :=
  (∀ x, ContinuousOn (u x) (Icc 0 b)) ∧
    ∀ f : E × ℝ → ℂ, (∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ f p) →
      (∀ y ∈ K, tsupport (fun s => f (y,s)) ⊆ Ioo 0 b) →
        ∃ C ≥ (0:ℝ), ∀ x, ‖∫ s in (0:ℝ)..b, f (q x,s) * u x s‖ ≤ C * ((l x)⁻¹)^n

namespace FlightFrameTimeRate

variable {K : Set E} {q : Ξ → E} {l : Ξ → ℝ} {b : ℝ} {n : ℕ}
  {u v : Ξ → ℝ → ℂ}

theorem of_bound (hK : IsCompact K) (hq : ∀ x, q x ∈ K) (hb : 0 < b)
    (hu : ∀ x, ContinuousOn (u x) (Icc 0 b)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ∀ s ∈ Icc 0 b, ‖u x s‖ ≤ C * ((l x)⁻¹)^n) :
    FlightFrameTimeRate K q l b n u := by
  refine ⟨hu, fun f hf _ => ?_⟩
  have hCont : ContinuousOn f (K ×ˢ Icc 0 b) :=
    fun p hp => (hf p hp).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hCont
  refine ⟨b * max M 0 * C, mul_nonneg (mul_nonneg hb.le (le_max_right _ _)) hC, fun x => ?_⟩
  have hPoint (s : ℝ) (hs : s ∈ uIoc 0 b) :
      ‖f (q x,s) * u x s‖ ≤ max M 0 * (C * ((l x)⁻¹)^n) := by
    rw [uIoc_of_le hb.le] at hs
    have hs' := Ioc_subset_Icc_self hs
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (h x s hs') (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ((hM (q x,s) ⟨hq x, hs'⟩).trans (le_max_left _ _))
        ((norm_nonneg _).trans (h x s hs')))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hPoint).trans_eq ?_
  rw [sub_zero, abs_of_pos hb]
  ring

theorem mul (h : FlightFrameTimeRate K q l b n u) (hq : ∀ x, q x ∈ K)
    {a : E × ℝ → ℂ} (ha : ∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ a p) :
    FlightFrameTimeRate K q l b n (fun x s => a (q x,s) * u x s) := by
  refine ⟨fun x => ?_, ?_⟩
  · have hCont : ContinuousOn a (K ×ˢ Icc 0 b) :=
      fun p hp => (ha p hp).continuousAt.continuousWithinAt
    exact (hCont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hq x, hs⟩)).mul (h.1 x)
  · intro f hf hSupport
    obtain ⟨M, hM, hBound⟩ := h.2 (fun p => f p * a p)
      (fun p hp => (hf p hp).mul (ha p hp))
      (fun y hy => tsupport_mul_subset_left.trans (hSupport y hy))
    exact ⟨M, hM, fun x => by simpa only [mul_assoc] using hBound x⟩

theorem add (h : FlightFrameTimeRate K q l b n u) (g : FlightFrameTimeRate K q l b n v)
    (hq : ∀ x, q x ∈ K) (hb : 0 < b) :
    FlightFrameTimeRate K q l b n (fun x s => u x s + v x s) := by
  refine ⟨fun x => (h.1 x).add (g.1 x), ?_⟩
  intro f hf hSupport
  obtain ⟨M, hM, hU⟩ := h.2 f hf hSupport
  obtain ⟨N, hN, hV⟩ := g.2 f hf hSupport
  refine ⟨M + N, add_nonneg hM hN, fun x => ?_⟩
  have hCont : ContinuousOn f (K ×ˢ Icc 0 b) :=
    fun p hp => (hf p hp).continuousAt.continuousWithinAt
  have hSlice : ContinuousOn (fun s => f (q x,s)) (Icc 0 b) :=
    hCont.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hq x, hs⟩)
  have hIntU : IntervalIntegrable (fun s => f (q x,s) * u x s) volume 0 b :=
    (hSlice.mul (h.1 x)).intervalIntegrable_of_Icc hb.le
  have hIntV : IntervalIntegrable (fun s => f (q x,s) * v x s) volume 0 b :=
    (hSlice.mul (g.1 x)).intervalIntegrable_of_Icc hb.le
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add hIntU hIntV, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hU x) (hV x))

theorem sum {ι : Type*} (S : Finset ι) (w : ι → Ξ → ℝ → ℂ)
    (h : ∀ i ∈ S, FlightFrameTimeRate K q l b n (w i))
    (hq : ∀ x, q x ∈ K) (hb : 0 < b) :
    FlightFrameTimeRate K q l b n (fun x s => ∑ i ∈ S, w i x s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => continuousOn_const, fun _ _ _ => ⟨0, le_rfl, fun _ => by simp⟩⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) hq hb

end FlightFrameTimeRate

end QG.Scalar.Fields
