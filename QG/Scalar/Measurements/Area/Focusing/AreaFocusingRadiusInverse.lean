import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Smooth inversion of the affine radius on a common parameter interval. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

private theorem fiber_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : X × ℝ → ℝ} {q : X × ℝ} (hR : DifferentiableAt ℝ R q) :
    HasDerivAt (fun t => R (q.1,t)) (fderiv ℝ R q (0,1)) q.2 :=
  hR.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))

private theorem fiberDecompose {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : (X × ℝ) →L[ℝ] ℝ) (x : X) (t : ℝ) :
    L (x,t) = L (x,0) + t * L (0,1) := by
  have h : (x,t) = (x,0) + t • ((0,1) : X × ℝ) := by simp
  conv_lhs => rw [h,map_add,map_smul,smul_eq_mul]

private def fiberEquiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (L : (X × ℝ) →L[ℝ] ℝ) (hL : L (0,1) ≠ 0) : (X × ℝ) ≃L[ℝ] X × ℝ :=
  ContinuousLinearEquiv.ofBijective ((ContinuousLinearMap.fst ℝ X ℝ).prod L) (by
    apply LinearMap.ker_eq_bot.mpr
    rintro ⟨x,t⟩ ⟨y,s⟩ he
    obtain ⟨hxy,hR⟩ := Prod.mk.inj he
    change x = y at hxy
    subst y
    change L (x,t) = L (x,s) at hR
    rw [fiberDecompose L x t,fiberDecompose L x s] at hR
    exact Prod.ext rfl ((mul_left_inj' hL).mp (add_left_cancel hR))) (by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨x,r⟩
    refine ⟨(x,(r - L (x,0)) / L (0,1)),?_⟩
    change (x,L (x,(r - L (x,0)) / L (0,1))) = (x,r)
    rw [fiberDecompose,div_mul_cancel₀ _ hL]
    exact Prod.ext rfl (by
      change L (x,0) + (r - L (x,0)) = r
      linarith))

set_option maxHeartbeats 500000 in
/-- Invert a joint radius map on a fixed open radial interval bracketed by the
endpoint radii for each parameter. The inverse keeps the parameter fixed,
is jointly smooth, and has the exact reciprocal derivative. -/
theorem affineRadius_inverse_of_bracket {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {m : ℕ} (hm : 1 ≤ m)
    {O : Set (X × ℝ)} (hO : IsOpen O)
    {R : X × ℝ → ℝ} (hR : ContDiffOn ℝ m R O)
    {P : Set X} (hP : IsOpen P) {l u c d : ℝ} (hlu : l < u)
    (hBox : P ×ˢ Icc l u ⊆ O)
    (hSlope : ∀ x ∈ P, ∀ t ∈ Ioo l u, 0 < deriv (fun s => R (x,s)) t)
    (hEnds : ∀ x ∈ P, R (x,l) ≤ c ∧ d ≤ R (x,u)) :
    ∃ τ : X × ℝ → ℝ, ContDiffOn ℝ m τ (P ×ˢ Ioo c d) ∧
      ∀ x ∈ P, ∀ r ∈ Ioo c d,
        τ (x,r) ∈ Ioo l u ∧ R (x,τ (x,r)) = r ∧
        (∀ s ∈ Ioo l u, R (x,s) = r → τ (x,r) = s) ∧
        HasDerivAt (fun s => τ (x,s)) (deriv (fun s => R (x,s)) (τ (x,r)))⁻¹ r := by
  have hm₀ : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
  let f (p : X × ℝ) := (p.1,R p)
  have hf : ContDiffOn ℝ m f O := contDiff_fst.contDiffOn.prodMk hR
  have hRline (x : X) (hx : x ∈ P) : ContinuousOn (fun s => R (x,s)) (Icc l u) :=
    hR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => hBox ⟨hx,hs⟩)
  have hMono (x : X) (hx : x ∈ P) : StrictMonoOn (fun s => R (x,s)) (Icc l u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l u) (hRline x hx)
    intro t ht
    rw [interior_Icc] at ht
    exact hSlope x hx t ht
  let τ (p : X × ℝ) := Function.invFunOn (fun s => R (p.1,s)) (Ioo l u) p.2
  have hAt (x : X) (hx : x ∈ P) (r : ℝ) (hr : r ∈ Ioo c d) :
      τ (x,r) ∈ Ioo l u ∧ R (x,τ (x,r)) = r := by
    have hIm := (hRline x hx).image_Ioo_of_strictMonoOn hlu.le (hMono x hx)
    have hIn : r ∈ (fun s => R (x,s)) '' Ioo l u := by
      rw [hIm]
      exact ⟨(hEnds x hx).1.trans_lt hr.1, hr.2.trans_le (hEnds x hx).2⟩
    exact ⟨Function.invFunOn_mem hIn,Function.invFunOn_eq hIn⟩
  have hUniq (x : X) (hx : x ∈ P) (r : ℝ) (hr : r ∈ Ioo c d) (s : ℝ) (hs : s ∈ Ioo l u)
      (he : R (x,s) = r) : τ (x,r) = s :=
    (hMono x hx).injOn (Ioo_subset_Icc_self (hAt x hx r hr).1) (Ioo_subset_Icc_self hs)
      ((hAt x hx r hr).2.trans he.symm)
  have hτAt (x : X) (hx : x ∈ P) (r : ℝ) (hr : r ∈ Ioo c d) :
      ContDiffAt ℝ m τ (x,r) := by
    let q : X × ℝ := (x,τ (x,r))
    obtain ⟨hq₂,hqr⟩ := hAt x hx r hr
    have hq : q ∈ O := hBox ⟨hx,Ioo_subset_Icc_self hq₂⟩
    have hRq := hR.contDiffAt (hO.mem_nhds hq)
    let L := fderiv ℝ R q
    have hL : L (0,1) ≠ 0 := by
      rw [← (fiber_deriv (hRq.differentiableAt hm₀)).deriv]
      exact (hSlope x hx _ hq₂).ne'
    let T := fiberEquiv L hL
    have hf' : HasFDerivAt f (T : (X × ℝ) →L[ℝ] X × ℝ) q := by
      simp only [T,fiberEquiv,ContinuousLinearEquiv.coe_ofBijective]
      exact (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt.prodMk
        (hRq.differentiableAt hm₀).hasFDerivAt
    have hfq := hf.contDiffAt (hO.mem_nhds hq)
    have heq : f q = (x,r) := Prod.ext rfl hqr
    let H := hfq.toOpenPartialHomeomorph f hf' hm₀
    have hTarget : (x,r) ∈ H.target := heq ▸ hfq.image_mem_toOpenPartialHomeomorph_target hf' hm₀
    have hInv : H.symm (x,r) = q := heq ▸ hfq.localInverse_apply_image hf' hm₀
    have hLoc : ContDiffAt ℝ m H.symm (x,r) := heq ▸ hfq.to_localInverse hf' hm₀
    apply hLoc.snd.congr_of_eventuallyEq
    have hClose : ∀ᶠ p in 𝓝 (x,r), (H.symm p).2 ∈ Ioo l u :=
      hLoc.snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hInv.symm ▸ hq₂))
    filter_upwards [hClose,H.open_target.mem_nhds hTarget,
      (hP.prod isOpen_Ioo).mem_nhds (show (x,r) ∈ P ×ˢ Ioo c d from ⟨hx,hr⟩)] with p hp hT hpP
    have he : ((H.symm p).1,R (H.symm p)) = p := H.right_inv hT
    have hPair : ((H.symm p).1,R (H.symm p)) = (p.1,p.2) := he
    have hp₁ : (H.symm p).1 = p.1 := (Prod.mk.inj hPair).1
    have hp₂ : R (p.1,(H.symm p).2) = p.2 := by
      rw [← hp₁]
      exact (Prod.mk.inj hPair).2
    rcases p with ⟨y,s⟩
    exact hUniq y hpP.1 s hpP.2 _ hp hp₂
  refine ⟨τ,fun p hp => (hτAt p.1 hp.1 p.2 hp.2).contDiffWithinAt,?_⟩
  intro x hx r hr
  obtain ⟨ht,he⟩ := hAt x hx r hr
  refine ⟨ht,he,hUniq x hx r hr,?_⟩
  have hCont : ContinuousAt (fun s => τ (x,s)) r :=
    (hτAt x hx r hr).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hq : (x,τ (x,r)) ∈ O := hBox ⟨hx,Ioo_subset_Icc_self ht⟩
  have hRq := hR.contDiffAt (hO.mem_nhds hq)
  have hD := fiber_deriv (hRq.differentiableAt hm₀)
  apply HasDerivAt.of_local_left_inverse hCont
    (hD.congr_deriv hD.deriv.symm) (hSlope x hx _ ht).ne'
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
  exact (hAt x hx s hs).2

end QG.Scalar.Laboratory
