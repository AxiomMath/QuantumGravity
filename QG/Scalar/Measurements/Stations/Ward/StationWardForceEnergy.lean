import QG.Scalar.Measurements.Stations.Ward.StationWardDriven
import QG.Scalar.Measurements.Stations.Ward.StationWardForceRectangle
import QG.Scalar.Measurements.Stations.Ward.StationWardMoveList

/-! Integrated displacement and velocity estimates for a forced multiplet.
All components of a high polar pair use the same centrifugal mass. -/

noncomputable section

open Filter Set MeasureTheory QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false
set_option maxHeartbeats 1400000

open private stationWardVirialCost_radialIntegral
  from QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost
open private stationWardMove_integralSum from QG.Scalar.Measurements.Stations.Ward.StationWardMoveList

private theorem stationWardQuietJets {Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : Y =ᶠ[𝓝 p] (fun _ => 0)) :
    angularSliceDeriv Y p = 0 ∧ radialSliceDeriv Y p = 0 := by
  have ht : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hx : Tendsto (fun r => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact ⟨(h.comp_tendsto ht).deriv_eq.trans (deriv_const _ _),
    (h.comp_tendsto hx).deriv_eq.trans (deriv_const _ _)⟩

def stationWardDriveCost (b : ℝ) (Y : ℝ × ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..b, ∫ r in (0:ℝ)..b, (Y (t,r))^2 + (angularSliceDeriv Y (t,r))^2

def stationWardForceCost (b : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..b, ∫ r in (0:ℝ)..b, (f (t,r))^2

theorem stationWardForceEnergy {ι : Type} [Fintype ι] {b h C : ℝ}
    (hb : 0 < b) (hh : h < b) (hC : 1 ≤ C)
    {W k : ℝ × ℝ → ℝ} {Y f : ι → ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (seedMasterGraphTriangle 1 b))
    (hw : ∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 →
      k p = p.2^2 * W p ∧ ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C*W p)
    (hy : ∀ i, StationWardDriven b h (Y i)) (hf : ∀ i, Continuous (f i))
    (hr : ∀ p ∈ seedMasterGraphTriangle 1 b, 0 < p.2 →
      (∑ i, (stationWaveResidual W (Y i) p)^2) ≤
        C * (∑ i, stationWaveDensity W (Y i) p) + 2 * ∑ i, (f i p)^2) :
    (∑ i, stationWardDriveCost b (Y i)) ≤
      2 * Real.exp ((2*C+1+1)*b) * ∑ i, stationWardForceCost b (f i) := by
  let R := Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b
  let E (p : ℝ × ℝ) := ∑ i, stationWaveDensity W (Y i) p
  let F (p : ℝ × ℝ) := ∑ i, stationWaveFlux (Y i) p
  let G (p : ℝ × ℝ) := ∑ i, (f i p)^2
  let H (i : ι) (p : ℝ × ℝ) := (Y i p)^2 + (angularSliceDeriv (Y i) p)^2
  let A (p : ℝ × ℝ) := ∑ i, H i p
  obtain ⟨E',F',hcE,hcF,haxis,rep,reg,hLower,hDiv⟩ :=
    stationWardForceCurrent hb (zero_le_one.trans hC) W k G Y hk hw
      (fun i p hp => (hy i).wave p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2)
      (fun i => (hy i).axis) hr
  have hG (p : ℝ × ℝ) : 0 ≤ G p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have quiet (p : ℝ × ℝ) (hp : p ∈ R) (hr : 0 < p.2) (ht : h < p.1+p.2) :
      E =ᶠ[𝓝 p] (fun _ => 0) ∧ F =ᶠ[𝓝 p] (fun _ => 0) ∧ A p = 0 := by
    have hQuiet : ∀ᶠ q in 𝓝 p, ∀ i, Y i =ᶠ[𝓝 q] (fun _ => 0) :=
      eventually_all.mpr fun i => ((hy i).silent hb p hp.1.1 hr ht).eventuallyEq_nhds
    refine ⟨?_,?_,?_⟩
    · filter_upwards [hQuiet] with q hq
      exact Finset.sum_eq_zero fun i _ => by
        obtain ⟨ht,hx⟩ := stationWardQuietJets (hq i)
        simp [stationWaveDensity,ht,hx,(hq i).eq_of_nhds]
    · filter_upwards [hQuiet] with q hq
      exact Finset.sum_eq_zero fun i _ => by
        rw [stationWaveFlux,(stationWardQuietJets (hq i)).1,mul_zero,zero_mul]
    · apply Finset.sum_eq_zero
      intro i _
      have hz := (hy i).silent hb p hp.1.1 hr ht
      simp [H,hz.eq_of_nhds,(stationWardQuietJets hz).1]
  obtain ⟨E₀,he,heq,_⟩ := stationWardSquareRep hh (E := E) hcE
    (fun p hp hx => (rep p hp hx).1)
    (fun p hp hx ht => (quiet p hp hx ht).1.eq_of_nhds)
  obtain ⟨F₀,hf₀,hfq,zero⟩ := stationWardSquareRep hh (E := F) hcF
    (fun p hp hx => (rep p hp hx).2)
    (fun p hp hx ht => (quiet p hp hx ht).2.1.eq_of_nhds)
  have current (p : ℝ × ℝ) (hp : p ∈ R) (hx : 0 < p.2) :
      A p ≤ E p ∧ (ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p) ∧
      -((2*C+1)*E p + 2*G p) ≤ angularSliceDeriv E p + radialSliceDeriv F p := by
    by_cases hl : p.1+p.2 ≤ b
    · have mem : p ∈ seedMasterGraphTriangle 1 b :=
        ⟨hp.2,hp.1.1,by rw [one_mul]; exact le_sub_iff_add_le.mpr hl⟩
      exact ⟨hLower p mem hx,reg p mem hx,hDiv p mem hx⟩
    obtain ⟨hz,hw,ha⟩ := quiet p hp hx (hh.trans (lt_of_not_ge hl))
    refine ⟨le_of_eq (ha.trans hz.eq_of_nhds.symm),
      ⟨contDiffAt_const.congr_of_eventuallyEq hz,contDiffAt_const.congr_of_eventuallyEq hw⟩,?_⟩
    rw [hz.eq_of_nhds,(stationWardQuietJets hz).1,(stationWardQuietJets hw).2]
    linarith only [hG p]
  have hcG : ContinuousOn G R := continuousOn_finsetSum _ fun i _ => (hf i).continuousOn.pow 2
  have bound := stationWardForceRectangle hb (show 0 ≤ 2*C+1 by linarith)
    E F E₀ F₀ G he hf₀ hcG
    (fun p hp hx => ⟨le_trans (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _)
      (sq_nonneg _)) (current p hp hx).1,hG p⟩)
    (fun t ht => zero _ (haxis t ht))
    (fun t ht => by
      have hp : (t,b) ∈ R := ⟨ht,hb.le,le_rfl⟩
      exact (hfq _ hp hb).trans (quiet _ hp hb
        (hh.trans_le (le_add_of_nonneg_left ht.1))).2.1.eq_of_nhds)
    (fun x hx => by
      have hp : (b,x) ∈ R := ⟨⟨hb.le,le_rfl⟩,hx.1.le,hx.2⟩
      exact (heq _ hp hx.1).trans (quiet _ hp hx.1
        (hh.trans_le (le_add_of_nonneg_right hx.1.le))).1.eq_of_nhds)
    (fun p hp hx => ⟨heq p hp hx,hfq p hp hx⟩)
    (fun p hp hx => (current p hp hx).2.1) (fun p hp hx => (current p hp hx).2.2)
  have hH (i : ι) : ContinuousOn (H i) R := by
    obtain ⟨hc,hd⟩ := (hy i).continuous hb hh
    exact (hc.pow 2).add (hd.pow 2)
  have hA : ContinuousOn A R := continuousOn_finsetSum _ fun i _ => hH i
  have slice {U : ℝ × ℝ → ℝ} (hU : ContinuousOn U R) {t : ℝ} (ht : t ∈ Icc 0 b) :
      IntervalIntegrable (fun r => U (t,r)) volume 0 b :=
    (hU.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)).intervalIntegrable_of_Icc hb.le
  have hInt {U : ℝ × ℝ → ℝ} (hU : ContinuousOn U R) :
      IntervalIntegrable (fun t => ∫ r in (0:ℝ)..b, U (t,r)) volume 0 b :=
    (stationWardVirialCost_radialIntegral hb.le hU).intervalIntegrable_of_Icc hb.le
  calc
    _ = ∫ t in (0:ℝ)..b, ∫ r in (0:ℝ)..b, A (t,r) :=
      (stationWardMove_integralSum hb hb hH).symm
    _ ≤ ∫ t in (0:ℝ)..b, ∫ r in (0:ℝ)..b, E₀ (t,r) := by
      apply intervalIntegral.integral_mono_on hb.le (hInt hA) (hInt he)
      intro t ht
      apply intervalIntegral.integral_mono_on_of_le_Ioo hb.le (slice hA ht) (slice he ht)
      intro r hr
      have hp : (t,r) ∈ R := ⟨ht,Ioo_subset_Icc_self hr⟩
      exact (current _ hp hr.1).1.trans_eq (heq _ hp hr.1).symm
    _ ≤ _ := bound.trans_eq (congrArg (_ * ·) (stationWardMove_integralSum hb hb
      (F := fun i p => (f i p)^2) (fun i => (hf i).continuousOn.pow 2)))

end QG.Scalar.Measurements.Stations
