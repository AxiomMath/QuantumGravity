import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRate
import QG.ScalarModel.Observables

/-! A time-integral rate for values and spatial derivatives along a moving center. -/

noncomputable section

namespace QG.Scalar.Fields

open Set MeasureTheory ScalarModel
open scoped ContDiff Topology Interval

set_option autoImplicit false

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {q : Ξ → E} {s : Ξ → ℝ} {T : ℝ} {j : ℕ}
  {z : E × ℝ → Space3} {φ : Ξ → ℝ → ℂ} {u v : Ξ → ℝ → Space3 → ℂ}

def FlightFrameTimeJetRate (K : Set E) (q : Ξ → E) (s : Ξ → ℝ) (T : ℝ) (j : ℕ)
    (z : E × ℝ → Space3) (φ : Ξ → ℝ → ℂ) (u : Ξ → ℝ → Space3 → ℂ) : Prop :=
  (∀ x, ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (u x t) (z (q x,t))) ∧
  FlightFrameTimeRate K q s T j (fun x t => φ x t * u x t (z (q x,t))) ∧
  ∀ a : E × ℝ → Space3, (∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ a p) →
    FlightFrameTimeRate K q s T j (fun x t =>
      φ x t * fderiv ℝ (u x t) (z (q x,t)) (a (q x,t)))

variable {f g : Ξ → ℝ → ℂ} in
theorem FlightFrameTimeRate.congr (h : FlightFrameTimeRate K q s T j f)
    (hT : 0 < T)
    (he : ∀ x, ∀ t ∈ Icc 0 T, f x t = g x t) :
    FlightFrameTimeRate K q s T j g := by
  refine ⟨fun x => (h.1 x).congr fun t ht => (he x t ht).symm, ?_⟩
  intro a ha hSupport
  obtain ⟨C, hC, hB⟩ := h.2 a ha hSupport
  refine ⟨C, hC, fun x => ?_⟩
  have hInt : (∫ t in (0:ℝ)..T, a (q x,t) * f x t) =
      ∫ t in (0:ℝ)..T, a (q x,t) * g x t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    intro t ht
    exact congrArg (a (q x,t) * ·) (he x t ht)
  rw [← hInt]
  exact hB x

theorem FlightFrameTimeJetRate.congr (h : FlightFrameTimeJetRate K q s T j z φ u)
    (hT : 0 < T)
    (he : ∀ x, ∀ t ∈ Icc 0 T, ∀ r, u x t r = v x t r) :
    FlightFrameTimeJetRate K q s T j z φ v := by
  have hEq x t ht : u x t = v x t := funext (he x t ht)
  refine ⟨fun x t ht => ?_, h.2.1.congr hT ?_, fun a ha => (h.2.2 a ha).congr hT ?_⟩
  · rw [← hEq x t ht]
    exact h.1 x t ht
  · intro x t ht
    rw [hEq x t ht]
  · intro x t ht
    rw [hEq x t ht]

theorem FlightFrameTimeJetRate.add (h : FlightFrameTimeJetRate K q s T j z φ u)
    (h' : FlightFrameTimeJetRate K q s T j z φ v)
    (hq : ∀ x, q x ∈ K) (hT : 0 < T) :
    FlightFrameTimeJetRate K q s T j z φ (fun x t r => u x t r + v x t r) := by
  refine ⟨fun x t ht => (h.1 x t ht).add (h'.1 x t ht), ?_, ?_⟩
  · simpa only [mul_add] using h.2.1.add h'.2.1 hq hT
  · intro a ha
    refine ((h.2.2 a ha).add (h'.2.2 a ha) hq hT).congr hT ?_
    intro x t ht
    rw [fderiv_fun_add (h.1 x t ht) (h'.1 x t ht), add_apply, mul_add]

theorem FlightFrameTimeJetRate.sum {ι : Type*} (S : Finset ι) (w : ι → Ξ → ℝ → Space3 → ℂ)
    (h : ∀ i ∈ S, FlightFrameTimeJetRate K q s T j z φ (w i))
    (hq : ∀ x, q x ∈ K) (hT : 0 < T) :
    FlightFrameTimeJetRate K q s T j z φ (fun x t r => ∑ i ∈ S, w i x t r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hZero : FlightFrameTimeRate K q s T j (fun _ _ => 0) :=
      ⟨fun _ => continuousOn_const, fun _ _ _ => ⟨0, le_rfl, fun _ => by simp⟩⟩
    simp only [Finset.sum_empty]
    refine ⟨fun _ _ _ => differentiableAt_const _, ?_, fun _ _ => ?_⟩ <;> simpa using hZero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk))) hq hT

theorem FlightFrameTimeJetRate.mul (h : FlightFrameTimeJetRate K q s T j z φ u)
    (hq : ∀ x, q x ∈ K) (hT : 0 < T)
    (hz : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ z p)
    {f : (E × ℝ) × Space3 → ℂ}
    (hf : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ f (p, z p)) :
    FlightFrameTimeJetRate K q s T j z φ (fun x t r => f ((q x,t),r) * u x t r) := by
  let graph (p : E × ℝ) := (p,z p)
  have hGraph (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ graph p :=
    contDiffAt_id.prodMk (hz p hp)
  have hValue (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 T) :
      ContDiffAt ℝ ∞ (fun p => f (graph p)) p := (hf p hp).comp p (hGraph p hp)
  have hSlice (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 T) :
      HasFDerivAt (fun r => f (p,r))
        ((fderiv ℝ f (graph p)).comp
          ((0 : Space3 →L[ℝ] E × ℝ).prod (ContinuousLinearMap.id ℝ Space3))) (z p) :=
    ((hf p hp).differentiableAt (by simp)).hasFDerivAt.comp (z p)
      ((hasFDerivAt_const (𝕜 := ℝ) p (z p)).prodMk (hasFDerivAt_id (z p)))
  refine ⟨fun x t ht => (hSlice (q x,t) ⟨hq x, ht⟩).differentiableAt.mul (h.1 x t ht), ?_, ?_⟩
  · simpa only [mul_left_comm] using h.2.1.mul hq hValue
  · intro a ha
    let dc (p : E × ℝ) : ℂ := fderiv ℝ f (graph p) (0,a p)
    have hdc (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ dc p :=
      (((hf p hp).fderiv_right (m := ∞) (by simp)).comp p (hGraph p hp)).clm_apply
        (contDiffAt_const.prodMk (ha p hp))
    refine (((h.2.2 a ha).mul hq hValue).add (h.2.1.mul hq hdc) hq hT).congr hT ?_
    intro x t ht
    let p := (q x,t)
    have hs := hSlice p ⟨hq x, ht⟩
    rw [fderiv_fun_mul hs.differentiableAt (h.1 x t ht), hs.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, graph, dc]
    ring

end QG.Scalar.Fields
