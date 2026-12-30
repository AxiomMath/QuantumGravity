import QG.Scalar.Measurements.NullFaces.Flux.StationProbeChart

/-! The probe chart on an incoming ray up to its axis point. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Measurements.Stations
open scoped ContDiff Topology

set_option autoImplicit false

/-- At the axis the reconstructed chart is the physical map, and the incoming
ray has the same first chart coordinate throughout the closed interval. -/
theorem flight_chart_ray {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ d t : ℝ} {P : QG.Scalar.Laboratory.SeedDiamondRawInputs e z τ d}
    {Q F : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v)
    (hRec : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 → P.q (Q p) = F p)
    {s : ℝ} (h₀ : t < s) (hs : s ≤ d) (hF : ContinuousAt F (s,0)) :
    P.q (Q (s,0)) = F (s,0) ∧
      ∀ r ∈ Icc 0 (s-t), (Q (s-r,r)).1 = (Q (s,0)).1 := by
  let ray (r : ℝ) : QuotientPoint := (s-r,r)
  have hRay : Continuous ray := (continuous_const.sub continuous_id).prodMk continuous_id
  have hRayZero : ray 0 = (s,0) := by simp [ray]
  have hDate (r : ℝ) (hr : r ≤ s-t) : t ≤ (ray r).1 := by
    change t ≤ s-r
    linarith
  have hCone (r : ℝ) : (ray r).1 + (ray r).2 ≤ d := by
    change s-r+r ≤ d
    linarith
  obtain ⟨hAxis, hAxisMem, hAxisZero⟩ := h.axis s ⟨h₀.le, hs⟩
  have hChartMem : Q (s,0) ∈ P.U ×ˢ P.S := by
    refine ⟨hAxisMem, ?_⟩
    rw [hAxisZero]
    exact P.arc ⟨le_rfl, P.rim_pos.le⟩
  have hChart : ContinuousAt P.q (Q (s,0)) :=
    (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hChartMem)).continuousAt
  have hAxisRay : ContinuousAt (fun r => Q (ray r)) 0 :=
    hAxis.continuousAt.comp_of_eq hRay.continuousAt hRayZero
  refine ⟨?_, ?_⟩
  · have hLeft : ContinuousAt (fun r => P.q (Q (ray r))) 0 :=
      hChart.comp_of_eq hAxisRay (congrArg Q hRayZero)
    have hRight : ContinuousAt (fun r => F (ray r)) 0 :=
      hF.comp_of_eq hRay.continuousAt hRayZero
    let _ : NeBot (𝓝[Ioo (0 : ℝ) (s-t)] 0) :=
      left_nhdsWithin_Ioo_neBot (sub_pos.mpr h₀)
    have hMem : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) (s-t)] 0, r ∈ Ioo 0 (s-t) := self_mem_nhdsWithin
    have hEq : (fun r => P.q (Q (ray r))) =ᶠ[𝓝[Ioo 0 (s-t)] 0] (fun r => F (ray r)) :=
      hMem.mono fun r hr => hRec (ray r) (hDate r hr.2.le) (hCone r) hr.1
    have hAtZero := tendsto_nhds_unique_of_eventuallyEq
      hLeft.continuousWithinAt hRight.continuousWithinAt hEq
    simpa only [hRayZero] using hAtZero
  · let clock (r : ℝ) := (Q (ray r)).1
    have hDeriv (r : ℝ) (hr : r ∈ Ioo 0 (s-t)) : HasDerivAt clock 0 r := by
      obtain ⟨hQ, _, _, ρ, κ, _, _, _, hIn, _, _⟩ :=
        h.interior (ray r) (hDate r hr.2.le) (hCone r) hr.1
      have hLine : HasDerivAt ray ((-1,1) : QuotientPoint) r :=
        ((hasDerivAt_id' r).const_sub s).prodMk (hasDerivAt_id' r)
      have hDiff := (hQ.differentiableAt (by simp)).hasFDerivAt
      apply (hDiff.fst.comp_hasDerivAt r hLine).congr_deriv
      change (fderiv ℝ Q (ray r) (-1,1)).1 = 0
      have hDir : ((-1,1) : QuotientPoint) = -((1,-1) : QuotientPoint) := by
        simp [Prod.neg_mk]
      rw [hDir, map_neg, hIn]
      simp [Prod.neg_mk]
    have hClock : ContinuousOn clock (Icc 0 (s-t)) := by
      intro r hr
      rcases hr.1.eq_or_lt with hZero | hPos
      · subst r
        exact hAxisRay.fst.continuousWithinAt
      · have hQ := (h.interior (ray r) (hDate r hr.2) (hCone r) hPos).1
        exact ((hQ.continuousAt.comp hRay.continuousAt).fst).continuousWithinAt
    intro r hr
    rcases hr.1.eq_or_lt with hZero | hPos
    · subst r
      simp
    have hSub : Icc 0 r ⊆ Icc 0 (s-t) := fun _ ha => ⟨ha.1, ha.2.trans hr.2⟩
    have hSlopeDiff : DifferentiableOn ℝ clock (Ioo 0 r) :=
      fun a ha => (hDeriv a ⟨ha.1, ha.2.trans_le hr.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨a, ha, hSlope⟩ := exists_deriv_eq_slope clock hPos (hClock.mono hSub) hSlopeDiff
    rw [(hDeriv a ⟨ha.1, ha.2.trans_le hr.2⟩).deriv, sub_zero] at hSlope
    have hClockEq : clock r = clock 0 :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp hSlope.symm).resolve_right hPos.ne')
    simpa only [clock, ray, sub_zero] using hClockEq

end QG.Scalar.Fields
