import QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost
import QG.Scalar.Measurements.Stations.Ward.StationWardForceCurrent

/-! Extending the advanced wave and the current representatives to a square.
Only the time derivative is needed on the part of the axis above the physical cone. -/

noncomputable section

open Filter Set MeasureTheory QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false
set_option maxHeartbeats 1400000

open private stationWardVirialCost_slices from QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

variable {h b : ℝ} {Y : ℝ × ℝ → ℝ}

private theorem stationWardSquare (hb : h < b)
    (hc : ContinuousOn Y (seedMasterGraphTriangle 1 b))
    (hz : ∀ p ∈ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b, h < p.1+p.2 → Y p = 0) :
    ContinuousOn Y (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) := by
  intro p hp
  have hcSum : ContinuousAt (fun q : ℝ × ℝ => q.1+q.2) p :=
    continuousAt_fst.add continuousAt_snd
  by_cases ht : p.1+p.2 < b
  · have mem (q : ℝ × ℝ) (hq : q ∈ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) (hl : q.1+q.2 < b) :
        q ∈ seedMasterGraphTriangle 1 b :=
      ⟨hq.2,hq.1.1,by rw [one_mul]; exact le_sub_iff_add_le.mpr hl.le⟩
    apply (hc p (mem p hp ht)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      hcSum.continuousWithinAt.eventually (gt_mem_nhds ht)] with q hq hl
    exact mem q hq hl
  · have lt := hb.trans_le (le_of_not_gt ht)
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [self_mem_nhdsWithin,
      hcSum.continuousWithinAt.eventually (lt_mem_nhds lt)] with q hq hl
    exact hz q hq hl

/-- The margin between the two cones allows the axis representatives
to be cut off without changing the physical current at any positive radius. -/
theorem stationWardSquareRep (hb : h < b) {F E : ℝ × ℝ → ℝ}
    (hc : ContinuousOn F (seedMasterGraphTriangle 1 b))
    (he : ∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 → F p = E p)
    (hz : ∀ p ∈ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b, 0 < p.2 → h < p.1+p.2 → E p = 0) :
    ∃ Z : ℝ × ℝ → ℝ, ContinuousOn Z (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) ∧
      (∀ p ∈ Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b, 0 < p.2 → Z p = E p) ∧
      ∀ p, F p = 0 → Z p = 0 := by
  let l := (h+b)/2
  have hl : h < l := by dsimp [l]; linarith
  have lb : l < b := by dsimp [l]; linarith
  let w (p : ℝ × ℝ) := min 1 (max 0 ((l-(p.1+p.2))/(l-h)))
  have hw : Continuous w := by unfold w; fun_prop
  have off (p : ℝ × ℝ) (hp : l < p.1+p.2) : w p = 0 := by
    simp only [w, max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hp.le) (sub_nonneg.mpr hl.le)),min_eq_right zero_le_one]
  refine ⟨fun q => w q * F q, stationWardSquare lb (hw.continuousOn.mul hc)
    (fun q _ hq => by rw [off q hq,zero_mul]),?_,fun p hp => by simp only [hp,mul_zero]⟩
  intro p hp hx
  change w p * F p = E p
  by_cases hp' : p.1+p.2 ≤ l
  · have ht : p ∈ seedMasterGraphTriangle 1 b :=
      ⟨hp.2,hp.1.1,by rw [one_mul]; exact le_sub_iff_add_le.mpr (hp'.trans lb.le)⟩
    rw [he p ht hx]
    rcases le_or_gt (p.1+p.2) h with hq | hq
    · have hone : w p = 1 := min_eq_left
        (le_max_of_le_right ((le_div_iff₀ (sub_pos.mpr hl)).mpr (by linarith)))
      rw [hone,one_mul]
    · rw [hz p hp hx hq,mul_zero]
  · have hq := lt_of_not_ge hp'
    rw [off p hq,zero_mul,hz p hp hx (hl.trans hq)]

structure StationWardDriven (b h : ℝ) (Y : ℝ × ℝ → ℝ) : Prop where
  wave : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 → ContDiffAt ℝ 2 Y p
  axis : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 Y (t,0) ∧ Y (t,0) = 0
  future : ∀ p : ℝ × ℝ, -b ≤ p.1 → h ≤ p.1+p.2 → 0 ≤ p.2 → Y p = 0

namespace StationWardDriven

theorem regular (A : StationWardDriven b h Y)
    (p : ℝ × ℝ) (ht : 0 ≤ p.1) (hr : p.1+p.2 ≤ b) (hx : 0 ≤ p.2) : ContDiffAt ℝ 1 Y p := by
  rcases hx.eq_or_lt with he | hp
  · have h := (A.axis p.1 ⟨ht,by linarith⟩).1
    rwa [show (p.1,0) = p from Prod.ext rfl he] at h
  exact (A.wave p ht hr hp).of_le (by norm_num)

theorem silent (A : StationWardDriven b h Y) (hb : 0 < b)
    (p : ℝ × ℝ) (ht : 0 ≤ p.1) (hx : 0 < p.2) (hl : h < p.1+p.2) :
    Y =ᶠ[𝓝 p] (fun _ => 0) := by
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show -b < p.1 by linarith)),
    continuous_snd.continuousAt.eventually (lt_mem_nhds hx),
    (continuous_fst.add continuous_snd).continuousAt.eventually (lt_mem_nhds hl)] with q h₁ h₂ h₃
  exact A.future q (le_of_lt h₁) (le_of_lt h₃) (le_of_lt h₂)

theorem continuous (A : StationWardDriven b h Y) (hb : 0 < b) (hl : h < b) :
    ContinuousOn Y (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) ∧
    ContinuousOn (angularSliceDeriv Y) (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b) := by
  have hReg (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 b) :=
    A.regular p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2 hp.1.1
  refine ⟨stationWardSquare hl (fun p hp => (hReg p hp).continuousAt.continuousWithinAt)
    (fun p hp hx => A.future p ((neg_nonpos.mpr hb.le).trans hp.1.1) hx.le hp.2.1),
    stationWardSquare hl (stationWardVirialCost_slices hReg).1 ?_⟩
  intro p hp hx
  have ht : -b < p.1 := (neg_lt_zero.mpr hb).trans_le hp.1.1
  have eq : (fun t => Y (t,p.2)) =ᶠ[𝓝 p.1] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds ht,lt_mem_nhds (sub_lt_iff_lt_add.mpr hx)] with t ht' hx'
    exact A.future (t,p.2) (le_of_lt ht') (sub_le_iff_le_add.mp (le_of_lt hx')) hp.2.1
  exact eq.deriv_eq.trans (deriv_const _ _)

end StationWardDriven

end QG.Scalar.Measurements.Stations
