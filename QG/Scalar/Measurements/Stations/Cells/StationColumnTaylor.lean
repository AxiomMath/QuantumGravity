import QG.Scalar.Measurements.Stations.Cells.StationColumnEntry
import QG.Scalar.Measurements.Stations.Cells.StationColumnLift
import QG.Scalar.Measurements.Stations.Cells.StationColumnJet
import QG.Scalar.Measurements.Stations.Cells.StationCellWavePull

/-! The characteristic Taylor lift and its residual in physical coordinates. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv_eq radialSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private wavePartial wavePartial_space from QG.Scalar.Measurements.Stations.Cells.StationCellWaveJet
open private wavePull_time wavePull_space from QG.Scalar.Measurements.Stations.Cells.StationCellWavePull

set_option autoImplicit false

private theorem columnShear_tangent {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (p : ℝ × ℝ) :
    let W := fun z : ℝ × ℝ => w (z.1+z.2,z.2)
    fderiv ℝ W p (0,1) - fderiv ℝ W p (1,0) = deriv (fun x => w (p.1+p.2,x)) p.2 := by
  intro W
  have hW : ContDiff ℝ ∞ W := hw.comp ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd)
  have hD := hW.differentiable (by simp) p
  rw [← radialSliceDeriv_eq hD,← angularSliceDeriv_eq hD]
  change deriv (fun x => w (p.1+x,x)) p.2 - deriv (fun t => w (t+p.2,p.2)) p.1 = _
  rw [wavePull_space hw,wavePull_time hw,
    wavePartial_space (hw.differentiable (by simp) (p.1+p.2,p.2))]
  unfold wavePartial
  rw [show ((1,1) : ℝ × ℝ) = (1,0)+(0,1) by ext <;> simp,map_add,add_sub_cancel_left]

theorem stationColumnTaylor {b e : ℝ} (he : 0 < e)
    {A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ (fun z => A z i j) p)
    (hV : ∀ i j, ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ (fun z => V z i j) p)
    {G : Fin 2 → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (G i))
    (hs : ∀ i, ∀ x : ℝ, x < e → G i x = 0) :
    ∃ (W : ℝ × ℝ → Fin 2 → ℝ) (g : Fin 2 → ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ W ∧ (∀ i, ContDiff ℝ ∞ (g i)) ∧
      (∀ s, W (s,0) = 0) ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 < e → g i p = 0) ∧
      (∀ i, ∀ x, W (b-x,x) i = G i x) ∧
      (∀ i, ∀ k ≤ 2, ∀ x, iteratedDeriv k (fun t => g i (t,x)) b = 0) ∧
      ∀ i p, stationPolarOperator A V W p i = g i (p.1+p.2,p.2) := by
  let unShear (z : ℝ × ℝ) := (z.1-z.2,z.2)
  let A' (i j : Fin 2) (p : ℝ × ℝ) := A (unShear p) i j
  let V' (i j : Fin 2) (p : ℝ × ℝ) := V (unShear p) i j
  have hMap : ContDiff ℝ ∞ unShear := (contDiff_fst.sub contDiff_snd).prodMk contDiff_snd
  have hA' (i j : Fin 2) (p : ℝ × ℝ) (hp : 0 < p.2) : ContDiffAt ℝ ∞ (A' i j) p :=
    (hA i j (unShear p) hp).comp p hMap.contDiffAt
  have hV' (i j : Fin 2) (p : ℝ × ℝ) (hp : 0 < p.2) : ContDiffAt ℝ ∞ (V' i j) p :=
    (hV i j (unShear p) hp).comp p hMap.contDiffAt
  obtain ⟨w,F,hw,hOff,hTrace,hTime,hRec⟩ := stationColumnLift (b := b) he hA' hV' hg hs 3
  have hGerm (i : Fin 2) (p : ℝ × ℝ) (hp : p.2 < e) : w i =ᶠ[𝓝 p] 0 :=
    (continuous_snd.continuousAt.eventually (gt_mem_nhds hp)).mono (hOff i)
  have hSupp (i : Fin 2) (p : ℝ × ℝ) (hp : p ∈ tsupport (w i)) : e ≤ p.2 := by
    by_contra! h
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hGerm i p h)) hp
  let g := stationColumnOp A' V' w
  have hg' := stationColumnJet hw
    (fun i j p hp => hA' i j p (he.trans_le (hSupp j p hp)))
    (fun i j p hp => hV' i j p (he.trans_le (hSupp j p hp))) hTime hRec
  let W (p : ℝ × ℝ) (i : Fin 2) := w i (p.1+p.2,p.2)
  have hW : ContDiff ℝ ∞ W := contDiff_pi.mpr fun i =>
    (hw i).comp ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd)
  refine ⟨W,g,hW,fun i => (hg' i).1,?_,?_,?_,fun i k hk x => (hg' i).2 k (Nat.lt_succ_of_le hk) x,?_⟩
  · intro s
    funext i
    exact hOff i _ he
  · intro i p hp
    have hFree : stationCellWaveOp 0 (w i) p = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hp.not_ge
        (hSupp i p ((stationCellWaveOp_smooth (hw i) (fun _ _ => contDiffAt_const)).2 hm))
    have hSpace (j : Fin 2) : deriv (fun x => w j (p.1,x)) p.2 = 0 := by
      have hZero : (fun x => w j (p.1,x)) =ᶠ[𝓝 p.2] (fun _ => 0) :=
        (gt_mem_nhds hp).mono fun x hx => hOff j (p.1,x) hx
      rw [hZero.deriv_eq,deriv_const]
    simp only [g,stationColumnOp,hFree,hSpace,hOff _ p hp,mul_zero,add_zero,Finset.sum_const_zero]
  · intro i x
    simpa only [W,sub_add_cancel] using hTrace i x
  · intro i p
    have hFree : stationWaveResidual 0 (fun z => W z i) p =
        stationCellWaveOp 0 (w i) (p.1+p.2,p.2) :=
      stationCellWavePull 0 (hw i) p.1 p.2
    rw [stationColumnEntry A V (hW.contDiffAt.of_le (by simp)) i,hFree]
    simp only [g,stationColumnOp,A',V',unShear,add_sub_cancel_right,W,
      columnShear_tangent (hw _)]

end QG.Scalar.Measurements.Stations
