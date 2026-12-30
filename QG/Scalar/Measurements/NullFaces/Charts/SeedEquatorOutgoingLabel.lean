import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal

/-! The characteristic label obtained by inverting the outgoing radial flow. -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry
open private incoming_constant_of_deriv_zero from QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem seedEquatorOutgoingLabel {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v U) {r₀ : ℝ} (h₀ : (0,r₀) ∈ U) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (0,r₀) ∈ O ∧ O ⊆ U ∧
      ∃ Y : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ Y O ∧ Y (0,r₀) = r₀ ∧
        InjOn (fun p : ℝ × ℝ => (p.1,Y p)) O ∧
        ∀ p ∈ O, 0 < fderiv ℝ Y p (0,1) ∧ fderiv ℝ Y p (1,v p) = 0 := by
  let A (p : ℝ × ℝ) : ℝ × ℝ := (1,v p)
  obtain ⟨ε,hε,Φ,hΦ,hInit,hFlow⟩ :=
    exists_smooth_local_flow hU (contDiffOn_const.prodMk hv : ContDiffOn ℝ ∞ A U) h₀
  let J := Ioo (-ε) ε
  let K := ball r₀ ε
  let B := J ×ˢ K
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_ball
  have hJ₀ : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hε,hε⟩
  have hB₀ : (0,r₀) ∈ B := ⟨hJ₀,mem_ball_self hε⟩
  have hInitial (r : ℝ) (hr : r ∈ K) : (0,r) ∈ ball ((0,r₀):ℝ × ℝ) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    simpa using ⟨hε, mem_ball.mp hr⟩
  let Q (p : ℝ × ℝ) := Φ ((0,p.2),p.1)
  let R (p : ℝ × ℝ) := (Q p).2
  have hArg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (((0 : ℝ),p.2),p.1)) :=
    (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
  have hQ : ContDiffOn ℝ ∞ Q B :=
    hΦ.comp hArg.contDiffOn (fun p hp => ⟨hInitial p.2 hp.2,hp.1⟩)
  have hQ₀ (r : ℝ) (hr : r ∈ K) : Q (0,r) = (0,r) := hInit _ (hInitial r hr)
  have hQ' (p : ℝ × ℝ) (hp : p ∈ B) :
      Q p ∈ U ∧ HasDerivAt (fun u => Q (u,p.2)) (A (Q p)) p.1 :=
    hFlow _ (hInitial p.2 hp.2) p.1 hp.1
  have hTime (p : ℝ × ℝ) (hp : p ∈ B) : (Q p).1 = p.1 := by
    have h := incoming_constant_of_deriv_zero (f := fun u => (Q (u,p.2)).1 - u)
      isOpen_Ioo (convex_Ioo _ _)
      (fun u hu => by
        have hd := ((hQ' (u,p.2) ⟨hu,hp.2⟩).2.hasFDerivAt.fst.hasDerivAt).sub (hasDerivAt_id u)
        change HasDerivAt ((fun x => (Q (x,p.2)).1) - id) 0 u
        simpa [A] using hd) hp.1 hJ₀
    rw [hQ₀ p.2 hp.2] at h
    linarith
  have hR₀ : HasDerivAt (fun r => R (0,r)) 1 r₀ := by
    apply (hasDerivAt_id r₀).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := r₀) hε)] with r hr
    exact congrArg Prod.snd (hQ₀ r hr)
  obtain ⟨F,hF₀,hFS,hF,hInv,hRadial⟩ :=
    seedIncoming_positiveFibreInverse hB hQ.snd hB₀ (by rw [hR₀.deriv]; norm_num)
  have hFId (p : ℝ × ℝ) (hp : p ∈ F.source) : F p = Q p := by
    rw [hF p]
    exact Prod.ext (hTime p (hFS hp)).symm rfl
  have hp₀ : (0,r₀) ∈ F.target := by
    have h := F.map_source hF₀
    rwa [hFId _ hF₀,hQ₀ r₀ (mem_ball_self hε)] at h
  let Y (p : ℝ × ℝ) := (F.symm p).2
  have hY : ContDiffOn ℝ ∞ Y F.target := hInv.snd
  have hQF (p : ℝ × ℝ) (hp : p ∈ F.target) : Q (F.symm p) = p :=
    (hFId _ (F.map_target hp)).symm.trans (F.right_inv hp)
  have hFSub : F.target ⊆ U := fun p hp =>
    hQF p hp ▸ (hQ' (F.symm p) (hFS (F.map_target hp))).1
  refine ⟨F.target,F.open_target,hp₀,hFSub,Y,hY,?_,?_,fun p hp => ?_⟩
  · have h := F.left_inv hF₀
    rw [hFId _ hF₀,hQ₀ r₀ (mem_ball_self hε)] at h
    exact congrArg Prod.snd h
  · intro p hp q hq he
    change (p.1,Y p) = (q.1,Y q) at he
    have he₁ := (Prod.mk.inj he).1
    have he₂ := (Prod.mk.inj he).2
    have hp' := (hRadial p hp).1
    have hq' := (hRadial q hq).1
    have he' : F.symm p = F.symm q := by
      apply Prod.ext
      · rw [hp',hq']
        exact he₁
      · exact he₂
    exact (F.right_inv hp).symm.trans ((congrArg F he').trans (F.right_inv hq))
  · obtain ⟨_,_,d,hd,_,hRd⟩ := hRadial p hp
    have hYd := (hY.contDiffAt (F.open_target.mem_nhds hp)).differentiableAt (by simp)
    have hYr := hYd.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    refine ⟨(hYr.unique hRd).symm ▸ inv_pos.mpr hd,?_⟩
    let a := F.symm p
    have ha : a ∈ F.source := F.map_target hp
    have hq := (hQ' a (hFS ha)).2
    rw [hQF p hp] at hq
    have hAlong := hYd.hasFDerivAt.comp_hasDerivAt_of_eq a.1 hq (hQF p hp).symm
    have hAlong' : HasDerivAt (fun u => Y (Q (u,a.2))) 0 a.1 := by
      apply (hasDerivAt_const a.1 a.2).congr_of_eventuallyEq
      have hNear : ∀ᶠ u in 𝓝 a.1, (u,a.2) ∈ F.source :=
        (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (F.open_source.mem_nhds ha)
      filter_upwards [hNear] with u hu
      rw [← hFId _ hu]
      have hEq := F.left_inv hu
      have hh := congrArg Prod.snd hEq
      exact hh
    exact hAlong.unique hAlong'

end QG.Scalar.Laboratory
