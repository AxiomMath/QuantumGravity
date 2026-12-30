import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredRawInputs

/-! The dates of shallow tilted graphs in the original signed seed chart. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- For every sufficiently shallow positive tilt, the whole closed graph stays in the
signed chart. Its ADM date strictly decreases, from below the future tip to zero at
the original rim. -/
theorem SeedDiamondRawInputs.seedMaster_tiltedDate
    (P : SeedDiamondRawInputs e z τ b) :
    ∃ t > 0, ∀ s ∈ Ioc 0 t,
      let γ (r : ℝ) : QuotientPoint := (s * (P.rim - r), r)
      let f (r : ℝ) := (P.q (γ r)).1
      (∀ r ∈ Icc 0 P.rim, γ r ∈ P.U ×ˢ P.S ∧ deriv f r < 0) ∧
        StrictAntiOn f (Icc 0 P.rim) ∧ f P.rim = 0 ∧
        ∀ r ∈ Ico 0 P.rim, 0 < f r ∧ f r < P.future := by
  let Γ (p : QuotientPoint) : QuotientPoint := (p.1 * (P.rim - p.2), p.2)
  let Ω := Γ ⁻¹' (P.U ×ˢ P.S)
  let A (p : QuotientPoint) := (fderiv ℝ P.q (Γ p) (-p.1, 1)).1
  have hΓ : Continuous Γ :=
    (continuous_fst.mul (continuous_const.sub continuous_snd)).prodMk continuous_snd
  have hOpen := P.open_u.prod P.open_s
  have hΩ : IsOpen Ω := hOpen.preimage hΓ
  have hDiff (p : QuotientPoint) (hp : p ∈ P.U ×ˢ P.S) :
      DifferentiableAt ℝ P.q p :=
    (P.smooth.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)
  have hA : ContinuousOn A Ω := by
    have hF := (P.smooth.continuousOn_fderiv_of_isOpen hOpen (by simp)).comp
      hΓ.continuousOn (show MapsTo Γ Ω (P.U ×ˢ P.S) from fun _ hp => hp)
    exact (hF.clm_apply (continuous_fst.neg.prodMk
      (continuous_const (y := (1 : ℝ)))).continuousOn).fst
  have hDeriv (s r : ℝ) (hp : (s,r) ∈ Ω) :
      HasDerivAt (fun u => (P.q (Γ (s,u))).1) (A (s,r)) r := by
    have hΓr : HasDerivAt (fun u => Γ (s,u)) (-s,1) r := by
      simpa [Γ] using
        (((hasDerivAt_const r P.rim).sub (hasDerivAt_id' r)).const_mul s).prodMk
          (hasDerivAt_id' r)
    have hQ := (hDiff (Γ (s,r)) hp).hasFDerivAt.comp_hasDerivAt_of_eq r hΓr rfl
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hQ
  let good := Ω ∩ A ⁻¹' Iio 0
  have hGood : IsOpen good := hA.isOpen_inter_preimage hΩ isOpen_Iio
  have hZeroTilt : ({0} : Set ℝ) ×ˢ Icc 0 P.rim ⊆ good := by
    rintro ⟨s,r⟩ hp
    have hs : s = 0 := mem_singleton_iff.mp hp.1
    subst s
    have hChart : (0,r) ∈ P.U ×ˢ P.S := ⟨P.zero_u, P.arc hp.2⟩
    have hpΩ : (0,r) ∈ Ω := by simpa [Ω, Γ] using hChart
    obtain ⟨_,d,hd,hRay⟩ := P.ray (0,r) hChart
    have hRayDate : HasDerivAt (fun u => (P.q (Γ (0,u))).1) (-d) r := by
      simpa [Γ] using hRay.hasFDerivAt.fst.hasDerivAt
    refine ⟨hpΩ, ?_⟩
    change A (0,r) < 0
    rw [← (hDeriv 0 r hpΩ).deriv, hRayDate.deriv]
    exact neg_lt_zero.mpr hd
  obtain ⟨W,V,hW,_,hW₀,hV,hWV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hGood hZeroTilt
  have hWZero : (0 : ℝ) ∈ W := hW₀ (mem_singleton 0)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hWZero)
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hTube (s r : ℝ) (hs : s ∈ Icc 0 t) (hr : r ∈ Icc 0 P.rim) :
      (s,r) ∈ good := by
    apply hWV
    refine ⟨hBall ?_, hV hr⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (by dsimp [t]; linarith)
  have hRim : P.rim ∈ Icc 0 P.rim := ⟨P.rim_pos.le, le_rfl⟩
  have hZero : 0 ∈ Icc 0 P.rim := ⟨le_rfl, P.rim_pos.le⟩
  have hAxisDate (u : ℝ) (hu : u ∈ P.U) :
      ∃ d < 0, HasDerivAt (fun a => (P.q (a,0)).1) d u := by
    let d := (fderiv ℝ P.q (u,0) (1,0)).1
    have hAxisLine := (hasDerivAt_id' u).prodMk (hasDerivAt_const u (0 : ℝ))
    have hQ := (hDiff (u,0) ⟨hu, P.arc hZero⟩).hasFDerivAt.comp_hasDerivAt u hAxisLine
    have hAxis : HasDerivAt (fun a => (P.q (a,0)).1) d u :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hQ
    have hAxisMap : HasDerivAt (fun a => radialMap P.q (a,0) 0) (d,0) u := by
      simpa only [radialMap, smul_zero] using hAxis.prodMk (hasDerivAt_const u (0 : Space3))
    have hNeg := (P.fields.vertex u hu).2.1
    change (deriv (fun a => radialMap P.q (a,0) 0) u).1 < 0 at hNeg
    rw [hAxisMap.deriv] at hNeg
    exact ⟨d, hNeg, hAxis⟩
  refine ⟨t, ht, ?_⟩
  intro s hs
  dsimp only
  have hSlope : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
  let f (r : ℝ) := (P.q (Γ (s,r))).1
  change (∀ r ∈ Icc 0 P.rim, Γ (s,r) ∈ P.U ×ˢ P.S ∧ deriv f r < 0) ∧
    StrictAntiOn f (Icc 0 P.rim) ∧ f P.rim = 0 ∧
    ∀ r ∈ Ico 0 P.rim, 0 < f r ∧ f r < P.future
  have hLine (r : ℝ) (hr : r ∈ Icc 0 P.rim) :
      HasDerivAt f (A (s,r)) r := hDeriv s r (hTube s r hSlope hr).1
  have hSign (r : ℝ) (hr : r ∈ Icc 0 P.rim) : deriv f r < 0 := by
    rw [(hLine r hr).deriv]
    exact (hTube s r hSlope hr).2
  have hAnti : StrictAntiOn f (Icc 0 P.rim) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun r hr => (hLine r hr).continuousAt.continuousWithinAt)
      (fun r hr => hSign r (interior_subset hr))
  have hRimDate : f P.rim = 0 := by simpa [f, Γ] using congrArg Prod.fst P.equator
  let g (v : ℝ) := (P.q (v * P.rim,0)).1
  have hVert (v : ℝ) (hv : v ∈ Icc 0 s) : ∃ d < 0, HasDerivAt g d v := by
    have hmem : (v * P.rim,0) ∈ P.U ×ˢ P.S := by
      simpa [Ω, Γ] using (hTube v 0 ⟨hv.1, hv.2.trans hs.2⟩ hZero).1
    obtain ⟨d,hd,h⟩ := hAxisDate (v * P.rim) hmem.1
    refine ⟨d * P.rim, mul_neg_of_neg_of_pos hd P.rim_pos, ?_⟩
    simpa [g, Function.comp_def] using h.comp v ((hasDerivAt_id' v).mul_const P.rim)
  have hVertAnti : StrictAntiOn g (Icc 0 s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro v hv
      obtain ⟨_,_,h⟩ := hVert v hv
      exact h.continuousAt.continuousWithinAt
    · intro v hv
      obtain ⟨d,hd,h⟩ := hVert v (interior_subset hv)
      rwa [h.deriv]
  have hTipLt : f 0 < P.future := by
    have h := hVertAnti ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
    have hTip : g 0 = P.future := by simpa [g] using congrArg Prod.fst P.tip
    simpa [f, Γ, ← hTip, g] using h
  refine ⟨fun r hr => ⟨(hTube s r hSlope hr).1, hSign r hr⟩, hAnti, hRimDate, ?_⟩
  intro r hr
  have hMem := Ico_subset_Icc_self hr
  exact ⟨hRimDate ▸ hAnti hMem hRim hr.2, (hAnti.antitoneOn hZero hMem hr.1).trans_lt hTipLt⟩

end QG.Scalar.Laboratory
