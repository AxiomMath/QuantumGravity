import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
import QG.ScalarModel.NullFace

/-! Derivatives of inverse optical coordinates on a fixed parameter slice. -/

noncomputable section

open Set Filter
open QG.ScalarModel.Null (Param)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The inverse chart reverses the clock on the axis and follows the incoming
null direction as the areal radius varies at fixed clock. -/
theorem stationOpticalRays {θ : Param}
    {H : OpenPartialHomeomorph (Param × ℝ × ℝ) (Param × ℝ × ℝ)}
    (hH : ContDiffOn ℝ ∞ H.symm H.target)
    {C ψ α v : (ℝ × ℝ) → ℝ} {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S) (h₀ : 0 ∈ S)
    {d : ℝ} (hIn : ∀ a ∈ U ×ˢ S, (θ,a.1+d,a.2) ∈ H.target)
    (hG : ∀ a : ℝ × ℝ, (θ,a) ∈ H.source → H (θ,a) = (θ,C a,ψ a^2*a.2))
    (hFirst : ∀ p ∈ H.source, (H p).1 = p.1)
    (hAxis : ∀ t, (θ,t,0) ∈ H.source → HasDerivAt (fun s => C (s,0)) (-α (t,0)) t)
    (hPos : ∀ a : ℝ × ℝ, (θ,a) ∈ H.source → 0 < ψ a ∧ 0 < α a ∧ 0 < v a)
    (hSlope : ∀ a : ℝ × ℝ, (θ,a) ∈ H.source →
      DifferentiableAt ℝ C a ∧ DifferentiableAt ℝ ψ a ∧
      fderiv ℝ C a (1,-v a) = 0 ∧
      fderiv ℝ (fun p => ψ p^2*p.2) a (1,-v a) < 0) :
    let q := fun a : ℝ × ℝ => (H.symm (θ,a.1+d,a.2)).2
    let T := fun u => (q (u,0)).1
    ContDiffOn ℝ ∞ q (U ×ˢ S) ∧ InjOn q (U ×ˢ S) ∧
    (∀ u ∈ U, q (u,0) = (T u,0) ∧ HasDerivAt T (-(α (T u,0))⁻¹) u) ∧
    (∀ a ∈ U ×ˢ S, (θ,q a) ∈ H.source ∧ C (q a) = a.1+d ∧ ψ (q a)^2*(q a).2 = a.2 ∧
      (0 < a.2 → 0 < (q a).2) ∧
      ∃ m > 0, HasDerivAt (fun r => q (a.1,r)) (-m,v (q a)*m) a.2) := by
  let J (a : ℝ × ℝ) := (θ,a.1+d,a.2)
  let q (a : ℝ × ℝ) := (H.symm (J a)).2
  let T (u : ℝ) := (q (u,0)).1
  let R (a : ℝ × ℝ) := ψ a^2*a.2
  let G₂ (a : ℝ × ℝ) := (C a-d,R a)
  change ContDiffOn ℝ ∞ q (U ×ˢ S) ∧ InjOn q (U ×ˢ S) ∧ _
  have hJ : ContDiff ℝ ∞ J := contDiff_const.prodMk
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hq : ContDiffOn ℝ ∞ q (U ×ˢ S) := (hH.comp hJ.contDiffOn hIn).snd
  have hRight (a : ℝ × ℝ) (ha : a ∈ U ×ˢ S) :
      (θ,q a) ∈ H.source ∧ C (q a) = a.1+d ∧ R (q a) = a.2 := by
    have hp := H.map_target (hIn a ha)
    have hInv := H.right_inv (hIn a ha)
    have hParam : (H.symm (J a)).1 = θ :=
      (hFirst _ hp).symm.trans (congrArg Prod.fst hInv)
    have hPre : H.symm (J a) = (θ,q a) := Prod.ext hParam rfl
    rw [hPre] at hp hInv
    rw [hG _ hp] at hInv
    exact ⟨hp, congrArg (fun p : Param × ℝ × ℝ => p.2.1) hInv,
      congrArg (fun p : Param × ℝ × ℝ => p.2.2) hInv⟩
  have hLeft (x : ℝ × ℝ) (hx : (θ,x) ∈ H.source) : q (G₂ x) = x := by
    have hJx : J (G₂ x) = H (θ,x) := by rw [hG x hx]; simp [J, G₂, R]
    simpa only [q, hJx] using congrArg Prod.snd (H.left_inv hx)
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨_, hCa, hRa⟩ := hRight a ha
    obtain ⟨_, hCb, hRb⟩ := hRight b hb
    rw [hab, hCb] at hCa
    rw [hab, hRb] at hRa
    exact Prod.ext (add_right_cancel hCa.symm) hRa.symm
  · intro u hu
    have hmem : (u,0) ∈ U ×ˢ S := ⟨hu,h₀⟩
    obtain ⟨hsrc, hC, hR⟩ := hRight (u,0) hmem
    have hψ : 0 < ψ (q (u,0)) := (hPos _ hsrc).1
    have hAxisPoint : q (u,0) = (T u,0) :=
      Prod.ext rfl ((mul_eq_zero.mp hR).resolve_left (pow_ne_zero 2 hψ.ne'))
    refine ⟨hAxisPoint, ?_⟩
    rw [hAxisPoint] at hsrc hC
    have hT : ContDiffOn ℝ ∞ T U := by
      have hLine : ContDiff ℝ ∞ (fun s : ℝ => (s,(0 : ℝ))) := contDiff_id.prodMk contDiff_const
      exact (hq.comp hLine.contDiffOn (fun _ hs => ⟨hs,h₀⟩)).fst
    have hTd := (hT.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp) |>.hasDerivAt
    let B (t : ℝ) := C (t,0)-d
    have hB : B (T u) = u := by
      change C (T u,0)-d = u
      rw [hC]; simp
    have hBd : HasDerivAt B (-α (T u,0)) (T u) := (hAxis _ hsrc).sub_const d
    have hNear : ∀ᶠ t in 𝓝 (T u), (θ,t,(0 : ℝ)) ∈ H.source :=
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
        (H.open_source.mem_nhds hsrc)
    have hInv : (fun t : ℝ => t) =ᶠ[𝓝 (T u)] T ∘ B := by
      filter_upwards [hNear] with t ht
      have htInv : q (B t,0) = (t,0) := by
        simpa [G₂, B, R] using hLeft (t,0) ht
      exact (congrArg Prod.fst htInv).symm
    have hComp := hTd.comp_of_eq (T u) hBd hB.symm
    have hMul : deriv T u * (-α (T u,0)) = 1 :=
      (hComp.congr_of_eventuallyEq hInv).unique (hasDerivAt_id' (T u))
    have hClock : deriv T u = -(α (T u,0))⁻¹ := by
      simpa only [inv_neg] using eq_inv_of_mul_eq_one_left hMul
    rwa [hClock] at hTd
  · intro a ha
    obtain ⟨hsrc,hC,hR⟩ := hRight a ha
    refine ⟨hsrc,hC,hR,?_,?_⟩
    · intro ha₂
      have hRpos : 0 < R (q a) := hR.symm ▸ ha₂
      exact pos_of_mul_pos_right hRpos (sq_nonneg (ψ (q a)))
    · let w : ℝ × ℝ := (1,-v (q a))
      let δ := fderiv ℝ R (q a) w
      obtain ⟨hCd,hψd,hClock,hRadius⟩ := hSlope _ hsrc
      have hδ : δ < 0 := hRadius
      have hRd : DifferentiableAt ℝ R (q a) := (hψd.pow 2).mul differentiableAt_snd
      let x (s : ℝ) := q a + s • w
      have hx : HasDerivAt x w 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (q a)
      have hx₀ : q a = x 0 := by simp [x]
      have hGd : HasDerivAt (G₂ ∘ x) (0,δ) 0 := by
        have hCd' := hCd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hx hx₀
        have hRd' := hRd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hx hx₀
        have hZero : fderiv ℝ C (q a) w = 0 := hClock
        simpa only [G₂, Function.comp_def, hZero] using (hCd'.sub_const d).prodMk hRd'
      have hAt : a = (G₂ ∘ x) 0 := by
        rw [Function.comp_apply, ← hx₀]
        exact Prod.ext (by change a.1 = C (q a)-d; rw [hC]; simp) hR.symm
      have hqAt := (hq.contDiffAt ((hU.prod hS).mem_nhds ha)).differentiableAt (by simp)
      have hxSrc : (θ,x 0) ∈ H.source := by rw [← hx₀]; exact hsrc
      have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), (θ,x s) ∈ H.source :=
        (continuousAt_const.prodMk hx.continuousAt) (H.open_source.mem_nhds hxSrc)
      have hInv : x =ᶠ[𝓝 0] q ∘ (G₂ ∘ x) := by
        filter_upwards [hNear] with s hs
        exact (hLeft _ hs).symm
      have hComp := hqAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hGd hAt
      have hEq : fderiv ℝ q a (0,δ) = w := (hComp.congr_of_eventuallyEq hInv).unique hx
      have hRescale : δ⁻¹ • ((0,δ) : ℝ × ℝ) = (0,1) :=
        Prod.ext (mul_zero _) (inv_mul_cancel₀ hδ.ne)
      have hUnit : fderiv ℝ q a (0,1) = δ⁻¹ • w := by
        rw [← hRescale, map_smul, hEq]
      let m := -δ⁻¹
      refine ⟨m, neg_pos.mpr (inv_lt_zero.mpr hδ), ?_⟩
      have hLine : HasDerivAt (fun r : ℝ => (a.1,r)) (0,1) a.2 :=
        (hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2)
      have hScale : δ⁻¹ • w = (-m,v (q a)*m) := by
        change (δ⁻¹ * 1,δ⁻¹ * -v (q a)) = (-(-δ⁻¹),v (q a) * -δ⁻¹)
        rw [mul_one, neg_neg, mul_neg, mul_neg, mul_comm (v (q a))]
      have hRadial := hqAt.hasFDerivAt.comp_hasDerivAt_of_eq a.2 hLine (Prod.eta a).symm
      rwa [hUnit, hScale] at hRadial

end QG.Scalar.Measurements.Stations
