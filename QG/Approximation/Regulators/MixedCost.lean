import QG.Approximation.Regulators.NumberGraphs

/-! A composable inclusive error bound on the two moving vacua and on the whole right-regularized space. It is uniform in the resolution, with bounds on projected labels. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {g s k m : ℕ} {a R ε ε' hbar : ℝ}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {E F G : Spectrum H} {x y z : H.E}

structure MixedCost (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (E F : Spectrum H) (x y : H.E) (k m : ℕ) (a R ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  ground : ∀ (B : Resolution g s) (l : List ProductLetter), l.length ≤ k → BoundedProduct B R l → ∃ v w,
    productGraph hh B U E l x v ∧ productGraph hh B U F l y w ∧
      InPower (occupationBasis hh U) m (v-w) ε
  regular : ∀ (B : Resolution g s) (l : List ProductLetter), l.length ≤ k → BoundedProduct B R l → ∀ u, ∃ v w,
    productGraph hh B U E l (regularizer hh U a u) v ∧
      productGraph hh B U F l (regularizer hh U a u) w ∧
      InPower (occupationBasis hh U) m (v-w) (ε * ‖u‖)

namespace MixedCost

theorem of_comparison (he : 0 ≤ ε) (h : ProductComparison hh U E F x k m a R ε) :
    MixedCost hh U E F x x k m a R ε := by
  refine ⟨he,?_,?_⟩
  · intro B l hl hb
    obtain ⟨v,w,hv,hw,_,t,ht,ht'⟩ := h.ground B l hl hb
    refine ⟨v,w,hv,hw,t,?_,ht'.le⟩
    rwa [numberScale,shiftLevel_spectrum]
  intro B l hl hb u
  obtain ⟨_,_,hc⟩ := h.regularized B l hl hb
  obtain ⟨v,w,hv,hw,heq,hq⟩ := hc u
  rw [heq] at hq
  refine ⟨v,w,hv,hw,?_⟩
  rwa [InPower,numberScale,shiftLevel_spectrum]

variable (h : MixedCost hh U E F x y k m a R ε)
include h

theorem operator (B : Resolution g s) (l : List ProductLetter) (hl : l.length ≤ k) (hb : BoundedProduct B R l) :
    ∃ A : Op H, ‖A‖ ≤ ε ∧ ∀ u, ∃ v w,
      productGraph hh B U E l (regularizer hh U a u) v ∧
      productGraph hh B U F l (regularizer hh U a u) w ∧
      A u = v-w ∧ (number hh U).graphBound m (A u) (ε * ‖u‖) := by
  have hr := h.regular B l hl hb
  obtain ⟨A,hA,ha⟩ := exists_boundedProductDifference E F (regularizer hh U a) l
    (hh := hh) (U := U) (B := B) h.nonneg (fun u => by
      obtain ⟨v,w,hv,hw,hq⟩ := hr u
      exact ⟨v,w,hv,hw,hq.norm⟩)
  refine ⟨A,hA,fun u => ?_⟩
  obtain ⟨v,w,hv,hw,hq⟩ := hr u
  obtain ⟨v',w',hv',hw',he⟩ := ha u
  rw [productGraph_unique hv' hv,productGraph_unique hw' hw] at he
  refine ⟨v,w,hv,hw,he,?_⟩
  rwa [he,← shiftLevel_spectrum]

theorem symm : MixedCost hh U F E y x k m a R ε := by
  refine ⟨h.nonneg,fun B l hl hb => ?_,fun B l hl hb u => ?_⟩
  · obtain ⟨v,w,hv,hw,hq⟩ := h.ground B l hl hb
    exact ⟨w,v,hw,hv,hq.symm⟩
  obtain ⟨v,w,hv,hw,hq⟩ := h.regular B l hl hb u
  exact ⟨w,v,hw,hv,hq.symm⟩

theorem trans (h' : MixedCost hh U F G y z k m a R ε') :
    MixedCost hh U E G x z k m a R (ε+ε') := by
  refine ⟨add_nonneg h.nonneg h'.nonneg,fun B l hl hb => ?_,fun B l hl hb u => ?_⟩
  · obtain ⟨v,w,hv,hw,hq⟩ := h.ground B l hl hb
    obtain ⟨w',t,hw',ht,hq'⟩ := h'.ground B l hl hb
    rw [productGraph_unique hw' hw] at hq'
    exact ⟨v,t,hv,ht,by simpa only [sub_add_sub_cancel] using hq.add hq'⟩
  obtain ⟨v,w,hv,hw,hq⟩ := h.regular B l hl hb u
  obtain ⟨w',t,hw',ht,hq'⟩ := h'.regular B l hl hb u
  rw [productGraph_unique hw' hw] at hq'
  exact ⟨v,t,hv,ht,by simpa only [sub_add_sub_cancel,add_mul] using hq.add hq'⟩

theorem mono {k' m' : ℕ} {R' : ℝ} (hk : k' ≤ k) (hm : m' ≤ m) (hr : R' ≤ R)
    (he : ε ≤ ε') : MixedCost hh U E F x y k' m' a R' ε' := by
  have grow (B : Resolution g s) l (hl : BoundedProduct B R' l) : BoundedProduct B R l := by
    intro i hi
    have hb := hl i hi
    cases i with
    | generator => trivial
    | _ => exact le_trans hb hr
  refine ⟨h.nonneg.trans he,fun B l hl hb => ?_,fun B l hl hb u => ?_⟩
  · obtain ⟨v,w,hv,hw,hq⟩ := h.ground B l (hl.trans hk) (grow B l hb)
    exact ⟨v,w,hv,hw,(hq.weaken hm).mono he⟩
  obtain ⟨v,w,hv,hw,hq⟩ := h.regular B l (hl.trans hk) (grow B l hb) u
  exact ⟨v,w,hv,hw,(hq.weaken hm).mono (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

end MixedCost
end QG.Approximation
