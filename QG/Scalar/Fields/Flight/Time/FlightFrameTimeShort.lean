import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice

/-! Bounds for the physical date and radius along the incoming optical characteristic. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_time_short {τ ε b : ℝ} {ψ α v : QuotientPoint → ℝ}
    {Q : QuotientPoint → QuotientPoint} (A : StationOpticalSlice τ ε ψ α v Q)
    (he : 2*b < ε) (hv : ∀ t ∈ Icc 0 (4*b), ∀ x ∈ Icc 0 (2*b), 1/2 ≤ v (t,x)) :
    ∀ s ∈ Icc 0 b, ∀ r ∈ Icc 0 b,
      (Q (s,r)).1 ∈ Icc 0 (4*b) ∧ (Q (s,r)).2 ∈ Icc 0 (2*b) := by
  intro s hs r hr
  let ray (u : ℝ) : QuotientPoint := (u,s+r-u)
  let T (u : ℝ) := (Q (ray u)).1
  let X (u : ℝ) := (Q (ray u)).2
  let J (u : ℝ) := fderiv ℝ Q (ray u) (1,-1)
  have hStartMem : (0 : ℝ) ∈ Icc 0 s := left_mem_Icc.mpr hs.1
  have hEndMem : s ∈ Icc 0 s := right_mem_Icc.mpr hs.1
  have hb : 0 ≤ b := hs.1.trans hs.2
  have hRayRad (u : ℝ) (hu : u ∈ Icc 0 s) : 0 ≤ (ray u).2 ∧ (ray u).2 ≤ 2*b := by
    change 0 ≤ s+r-u ∧ s+r-u ≤ 2*b
    exact ⟨by linarith only [hu.2, hr.1], by linarith only [hu.1, hs.2, hr.2]⟩
  have hInside (u : ℝ) (hu : u ∈ Icc 0 s) : ray u ∈ stationOpticalSquare ε := by
    have hRad := hRayRad u hu
    have hNeg : -ε < 0 := neg_lt_zero.mpr A.width
    have huUpper : u < ε := by linarith only [hu.2, hs.2, hb, he]
    exact ⟨⟨hNeg.trans_le hu.1, huUpper⟩, hNeg.trans_le hRad.1, hRad.2.trans_lt he⟩
  have hStart : Q (ray 0) = (0,s+r) := by
    have hEquator : s+r ∈ stationOpticalInterval ε := by
      simpa only [ray, sub_zero] using (hInside 0 hStartMem).2
    simpa only [ray, sub_zero] using A.equator _ hEquator
  have hTZero : T 0 = 0 := congrArg Prod.fst hStart
  have hXZero : X 0 = s+r := congrArg Prod.snd hStart
  have hRayDeriv (u : ℝ) (hu : u ∈ Icc 0 s) : HasDerivAt (Q ∘ ray) (J u) u := by
    have hOpen : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
    have hQ := ((A.smooth.contDiffAt (hOpen.mem_nhds (hInside u hu))).differentiableAt
      (by simp)).hasFDerivAt
    have hLine : HasDerivAt ray (1,-1) u :=
      (hasDerivAt_id' u).prodMk ((hasDerivAt_id' u).const_sub (s+r))
    exact hQ.comp_hasDerivAt u hLine
  have hT (u : ℝ) (hu : u ∈ Icc 0 s) : HasDerivAt T (J u).1 u :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hRayDeriv u hu)
  have hX (u : ℝ) (hu : u ∈ Icc 0 s) : HasDerivAt X (J u).2 u :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hRayDeriv u hu)
  have hJets (u : ℝ) (hu : u ∈ Icc 0 s) : 0 < (J u).1 ∧ (J u).2 = -v (Q (ray u)) * (J u).1 := by
    have h := A.jets (ray u) (hInside u hu)
    exact ⟨h.2.1, h.2.2.2⟩
  have hTCont : ContinuousOn T (Icc 0 s) :=
    fun u hu => (hT u hu).continuousAt.continuousWithinAt
  have hTStrict : StrictMonoOn T (Icc 0 s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hTCont fun u hu => ?_
    have hu' := interior_subset hu
    rw [(hT u hu').deriv]
    exact (hJets u hu').1
  have hTMono := hTStrict.monotoneOn
  have hTNonneg (u : ℝ) (hu : u ∈ Icc 0 s) : 0 ≤ T u :=
    hTZero ▸ hTMono hStartMem hu hu.1
  have hXAnti : AntitoneOn X (Icc 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (hX u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hX u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu' := interior_subset hu
    have hvPos := (A.pos _ (A.image _ (hInside u hu'))).2.2
    rw [(hX u hu').deriv, (hJets u hu').2]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hvPos.le) (hJets u hu').1.le
  have hXBand (u : ℝ) (hu : u ∈ Icc 0 s) : X u ∈ Icc 0 (2*b) := by
    constructor
    · rcases eq_or_lt_of_le (hRayRad u hu).1 with hc | hp
      · have hSym : X u = -X u := by
          have hFixed : ((ray u).1, -(ray u).2) = ray u :=
            Prod.ext rfl (by rw [← hc, neg_zero])
          have h := congrArg Prod.snd (A.reflect (ray u) (hInside u hu))
          simpa only [X, hFixed] using h
        linarith only [hSym]
      · exact (A.radius _ (hInside u hu) hp).le
    · calc
        X u ≤ X 0 := hXAnti hStartMem hu hu.1
        _ = s+r := hXZero
        _ ≤ 2*b := by linarith only [hs.2, hr.2]
  have hTUpper : T s ≤ 4*b := by
    by_contra! hOver
    have hMid : 4*b ∈ Icc (T 0) (T s) :=
      ⟨by rw [hTZero]; positivity, hOver.le⟩
    obtain ⟨u, hu, hTu⟩ := intermediate_value_Icc hs.1 hTCont hMid
    have huLt : u < s := lt_of_le_of_ne hu.2 (by
      intro heq
      rw [heq] at hTu
      exact hOver.ne' hTu)
    have hInto (t : ℝ) (ht : t ∈ Icc 0 u) : t ∈ Icc 0 s :=
      ⟨ht.1, ht.2.trans hu.2⟩
    let H (t : ℝ) := X t + T t / 2
    have hH (t : ℝ) (ht : t ∈ Icc 0 u) :
        HasDerivAt H ((1/2 - v (Q (ray t))) * (J t).1) t := by
      have ht' := hInto t ht
      have h := (hX t ht').add ((hT t ht').div_const 2)
      rw [(hJets t ht').2] at h
      convert h using 1
      ring
    have hHAnti : AntitoneOn H (Icc 0 u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht => (hH t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hH t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' := interior_subset ht
      have ht'' := hInto t ht'
      have hDate : T t ∈ Icc 0 (4*b) :=
        ⟨hTNonneg t ht'', (hTMono ht'' hu ht'.2).trans_eq hTu⟩
      have hSpeed : 1/2 ≤ v (Q (ray t)) := hv (T t) hDate (X t) (hXBand t ht'')
      rw [(hH t ht').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hSpeed) (hJets t ht'').1.le
    have hCompare := hHAnti (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
    change X u + T u / 2 ≤ X 0 + T 0 / 2 at hCompare
    rw [hTu, hXZero, hTZero] at hCompare
    have hRayPos : 0 < (ray u).2 := by
      change 0 < s+r-u
      linarith only [hr.1, huLt]
    have hPos : 0 < X u := A.radius _ (hInside u hu) hRayPos
    linarith only [hCompare, hPos, hs.2, hr.2]
  have hRayEnd : ray s = (s,r) := Prod.ext rfl (by dsimp only [ray]; ring)
  simpa only [T, X, hRayEnd] using
    And.intro (show T s ∈ Icc 0 (4*b) from ⟨hTNonneg s hEndMem, hTUpper⟩) (hXBand s hEndMem)

end QG.Scalar.Fields
