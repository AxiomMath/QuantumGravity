import QG.Scalar.Measurements.Stations.Cells.StationCellFurther
import QG.Scalar.Measurements.Stations.Cells.StationCellWaveLift
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-! Extra transverse derivatives for a classical extension without extra cell moments. -/

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private shear_jet from QG.Scalar.Measurements.Stations.Cells.StationCellWaveLift

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Start three more primitives at the tip. Only the prescribed list
through d will enter the uniform estimates. The residual in coordinates
(τ,x) vanishes through d+2 along τ=b and stays away from the axis. -/
theorem stationWaveTaylor {V : ℝ × ℝ → ℝ} {F : ℕ → ℝ → ℝ} {d : ℕ} {b e : ℝ}
    (he : 0 < e) (hV : ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ V p)
    (hf : ∀ j ≤ d, ContDiff ℝ ∞ (F j))
    (hs : ∀ j ≤ d, ∀ x : ℝ, x < e → F j x = 0)
    (hr : ∀ j < d, ∀ x, 2 * deriv (F (j+1)) x + deriv (deriv (F j)) x =
      stationCellForce (fun i r => stationWaveTime V i (b-r,r)) F j x) :
    ∃ W g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ g ∧
      (∀ s : ℝ, W =ᶠ[𝓝 (s,0)] (fun _ => 0)) ∧
      (∀ p : ℝ × ℝ, p.2 < e → g p = 0) ∧
      (∀ j ≤ d, ∀ x, stationWaveTime W j (b-x,x) = F j x) ∧
      (∀ j ≤ d+2, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0) ∧
      stationWaveResidual V W = g ∘ stationCellShear := by
  let H (i : ℕ) (r : ℝ) := stationWaveTime V i (b-r,r)
  have hh (i) (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ ∞ (H i) x := by
    refine contDiffAt_infty.mpr fun k => ?_
    have h := stationWaveTime_regular i k (p := (b-x,x)) ((hV _ hx).of_le (by simp))
    exact h.comp x (f := fun r => (b-r,r))
      ((contDiffAt_const.sub contDiffAt_id).prodMk contDiffAt_id)
  obtain ⟨L,hL,hLf,hLs,hLr⟩ := stationCellFurther he hh hf hs hr (d+3) (by omega)
  obtain ⟨w,hw,hZero,hTrace⟩ := stationCellTaylorPolynomial b (d+3) L hLf
  let Q (p : ℝ × ℝ) := V (p.1-p.2,p.2)
  let g := stationCellWaveOp Q w
  have hOff (p : ℝ × ℝ) (hp : p.2 < e) : w p = 0 :=
    hZero p fun i hi => hLs i hi _ hp
  have hSupp (p : ℝ × ℝ) (hp : p ∈ tsupport w) : e ≤ p.2 := by
    by_contra! h
    have hw0 : w =ᶠ[𝓝 p] 0 :=
      (continuous_snd.continuousAt.eventually (gt_mem_nhds h)).mono fun q hq => hOff q hq
    exact notMem_tsupport_iff_eventuallyEq.mpr hw0 hp
  have hQ (p : ℝ × ℝ) (hp : p ∈ tsupport w) : ContDiffAt ℝ ∞ Q p :=
    (hV (p.1-p.2,p.2) (he.trans_le (hSupp p hp))).comp p (f := fun z => (z.1-z.2,z.2))
      ((contDiffAt_fst.sub contDiffAt_snd).prodMk contDiffAt_snd)
  have hFace : (fun i x => iteratedDeriv i (fun t => Q (t,x)) b) = H := by
    funext i x
    change iteratedDeriv i (fun t => V (t-x,x)) b = iteratedDeriv i (fun t => V (t,x)) (b-x)
    rw [iteratedDeriv_comp_sub_const (f := fun t => V (t,x))]
  obtain ⟨hg,hgs⟩ := stationCellWaveOp_smooth hw hQ
  have hJets := stationCellWaveJet hw hQ hTrace (by rw [hFace]; exact hLr)
  have hMap : ContDiff ℝ ∞ (⇑stationCellShear) :=
    (contDiff_fst.add contDiff_snd).prodMk contDiff_snd
  refine ⟨w ∘ stationCellShear,g,hw.comp hMap,hg,?_,?_,?_,?_,?_⟩
  · intro s
    filter_upwards [continuous_snd.continuousAt.eventually
      (gt_mem_nhds (show (s,(0:ℝ)).2 < e from he))] with p hp
    exact hOff (stationCellShear p) hp
  · intro p hp
    exact image_eq_zero_of_notMem_tsupport fun h => hp.not_ge (hSupp p (hgs h))
  · intro j hj x
    change iteratedDeriv j (fun t => (w ∘ stationCellShear) (t,x)) (b-x) = F j x
    rw [shear_jet,sub_add_cancel,hTrace j (by omega),hL j hj]
  · exact fun j hj x => hJets j (Nat.lt_succ_of_le hj) x
  · funext p
    have hOp := stationCellWavePull Q hw p.1 p.2
    rw [show Q (p.1+p.2,p.2) = V p by simp [Q]] at hOp
    exact hOp

end QG.Scalar.Measurements.Stations
