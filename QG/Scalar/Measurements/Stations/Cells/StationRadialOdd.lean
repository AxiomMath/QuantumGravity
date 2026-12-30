import QG.Scalar.Geometry.Flow.JointCalculus
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Odd reflection of a radial field through the axis. -/

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

noncomputable section

/-- Reflect a field with a change of sign on the negative radial half-plane. -/
def stationRadialOdd (Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.2 then Y p else -Y (p.1,-p.2)

private theorem continuous_stationRadialOdd {Y : ℝ × ℝ → ℝ}
    (hc : ContinuousOn Y (univ ×ˢ Ici 0)) (h0 : ∀ t : ℝ, Y (t,0) = 0) :
    Continuous (stationRadialOdd Y) := by
  have hpos : ContinuousOn (stationRadialOdd Y) (univ ×ˢ Ici 0) :=
    hc.congr fun p hp => ite_eq_left hp.2
  have hreflect : MapsTo (fun p : ℝ × ℝ => (p.1,-p.2)) (univ ×ˢ Iic 0) (univ ×ˢ Ici 0) :=
    fun p hp => ⟨mem_univ _, show 0 ≤ -p.2 from neg_nonneg.mpr hp.2⟩
  have hneg : ContinuousOn (stationRadialOdd Y) (univ ×ˢ Iic 0) := by
    refine (hc.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn hreflect).neg.congr ?_
    rintro ⟨t,x⟩ hp
    have hle : x ≤ 0 := hp.2
    rcases hle.eq_or_lt with rfl | h
    · simp [stationRadialOdd, h0]
    · exact ite_eq_right h.not_ge
  rw [← continuousOn_univ]
  refine (hpos.union_of_isClosed hneg (isClosed_univ.prod isClosed_Ici)
    (isClosed_univ.prod isClosed_Iic)).mono ?_
  intro p _
  rcases le_total 0 p.2 with h | h
  · exact Or.inl ⟨mem_univ _, h⟩
  · exact Or.inr ⟨mem_univ _, h⟩

/-- Continuous time and radial derivatives on the positive side give joint C¹ regularity
of the odd extension at the axis. -/
theorem stationRadialOdd_axis {l R : ℝ} (hR : 0 < R)
    {Y T X : ℝ × ℝ → ℝ}
    (hc : ContinuousOn Y (univ ×ˢ Ici 0))
    (ht : ContinuousOn T (univ ×ˢ Ici 0))
    (hx : ContinuousOn X (univ ×ˢ Ici 0))
    (h0 : ∀ t, Y (t,0) = 0 ∧ T (t,0) = 0)
    (hT : ∀ t x : ℝ, 0 < x → HasDerivAt (fun s => Y (s,x)) (T (t,x)) t)
    (hX : ∀ t x : ℝ, l < t → 0 < x → x < R →
      HasDerivAt (fun r => Y (t,r)) (X (t,x)) x)
    (s : ℝ) (hs : l < s) :
    ContDiffAt ℝ 1 (stationRadialOdd Y) (s,0) := by
  have hYc := continuous_stationRadialOdd hc fun t => (h0 t).1
  have hTc := continuous_stationRadialOdd ht fun t => (h0 t).2
  let G (p : ℝ × ℝ) := X (p.1,|p.2|)
  have hGc : Continuous G := by
    refine hx.comp_continuous (continuous_fst.prodMk continuous_snd.abs) ?_
    exact fun p => ⟨mem_univ _, abs_nonneg p.2⟩
  have htime (t x : ℝ) :
      HasDerivAt (fun u => stationRadialOdd Y (u,x)) (stationRadialOdd T (t,x)) t := by
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · simpa only [stationRadialOdd, ite_eq_right hneg.not_ge, Pi.neg_def] using
        (hT t (-x) (neg_pos.mpr hneg)).neg
    · simpa [stationRadialOdd, h0] using hasDerivAt_const t (0 : ℝ)
    · simpa only [stationRadialOdd, ite_eq_left hpos.le] using hT t x hpos
  have hoff (t x : ℝ) (hlt : l < t) (hb : |x| < R) (hn : x ≠ 0) :
      HasDerivAt (fun r => stationRadialOdd Y (t,r)) (G (t,x)) x := by
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · rw [abs_of_neg hneg] at hb
      have hder : HasDerivAt (fun r => -Y (t,-r)) (G (t,x)) x := by
        simpa only [G, abs_of_neg hneg, Pi.neg_def, Function.comp_def,
          neg_smul, one_smul, neg_neg] using
          ((hX t (-x) hlt (neg_pos.mpr hneg) hb).scomp x (hasDerivAt_id' x).neg).neg
      refine hder.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hneg] with r hr
      exact ite_eq_right (show r < 0 from hr).not_ge
    · rw [abs_of_pos hpos] at hb
      have hder : HasDerivAt (fun r => Y (t,r)) (G (t,x)) x := by
        simpa only [G, abs_of_pos hpos] using hX t x hlt hpos hb
      refine hder.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with r hr
      exact ite_eq_left (show 0 < r from hr).le
  have haxis (t : ℝ) (hlt : l < t) :
      HasDerivAt (fun r => stationRadialOdd Y (t,r)) (G (t,0)) 0 := by
    let f (r : ℝ) := stationRadialOdd Y (t,r)
    let g (r : ℝ) := G (t,r)
    have hf : Continuous f := hYc.comp (continuous_const.prodMk continuous_id)
    have hg : Continuous g := hGc.comp (continuous_const.prodMk continuous_id)
    have hp (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt f (g r) r :=
      hoff t r hlt (by simpa only [abs_of_pos hr.1] using hr.2) hr.1.ne'
    have hm (r : ℝ) (hr : r ∈ Ioo (-R) 0) : HasDerivAt f (g r) r :=
      hoff t r hlt (abs_lt.mpr ⟨hr.1, hr.2.trans hR⟩) hr.2.ne
    have hright : HasDerivWithinAt f (g 0) (Ici 0) 0 := by
      refine hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun r hr => (hp r hr).differentiableAt.differentiableWithinAt)
        hf.continuousAt.continuousWithinAt (Ioo_mem_nhdsGT hR) ?_
      refine (hg.continuousAt.continuousWithinAt : ContinuousWithinAt g (Ioi 0) 0).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      exact (hp r hr).deriv.symm
    have hleft : HasDerivWithinAt f (g 0) (Iic 0) 0 := by
      have hR' : -R < 0 := neg_lt_zero.mpr hR
      refine hasDerivWithinAt_Iic_of_tendsto_deriv
        (fun r hr => (hm r hr).differentiableAt.differentiableWithinAt)
        hf.continuousAt.continuousWithinAt (Ioo_mem_nhdsLT hR') ?_
      refine (hg.continuousAt.continuousWithinAt : ContinuousWithinAt g (Iio 0) 0).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hR'] with r hr
      exact (hm r hr).deriv.symm
    simpa using hleft.union hright
  let O := Ioi l ×ˢ Ioo (-R) R
  have ho : IsOpen O := isOpen_Ioi.prod isOpen_Ioo
  have hjoint : ContDiffOn ℝ 1 (stationRadialOdd Y) O := by
    refine QG.Scalar.Geometry.Dirichlet.contDiffOn_prod_of_directions (n := 0) ho ?_ ?_
    · intro w
      refine ⟨fun p => w • stationRadialOdd T p, ?_, ?_⟩
      · exact contDiffOn_zero.mpr (hTc.continuousOn.const_smul w)
      · intro p _
        have hline : HasDerivAt (fun h : ℝ => p.1 + h • w) w 0 := by
          simpa only [smul_eq_mul, one_mul] using
            ((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add p.1
        exact (htime p.1 p.2).scomp_of_eq 0 hline (by simp)
    · refine ⟨G, contDiffOn_zero.mpr hGc.continuousOn, ?_⟩
      rintro ⟨t,x⟩ hp
      by_cases h : x = 0
      · subst x
        exact haxis t hp.1
      · exact hoff t x hp.1 (abs_lt.mpr hp.2) h
  have hmem : (s,0) ∈ O := ⟨hs, neg_lt_zero.mpr hR, hR⟩
  exact (hjoint _ hmem).contDiffAt (ho.mem_nhds hmem)


end

end QG.Scalar.Measurements.Stations
