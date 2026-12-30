import QG.Scalar.Measurements.Stations.Waves.StationWaveDifference
import QG.Scalar.Measurements.Stations.Waves.StationWaveTaylor
import QG.Scalar.Measurements.Stations.Waves.StationWavePatch
import QG.Scalar.Measurements.Stations.Cells.StationCellZeroTimeJoint
import QG.Scalar.Measurements.Stations.Cells.StationRadialAdvanced

/-! Classical realization of the prescribed physical traces on the closed ball. -/

open Set Filter QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWavePotential_principal from QG.Scalar.Measurements.Stations.Waves.StationWavePotential

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Solve the characteristic problem for one mode of the selected list.
The two physical coefficients need only agree with the analytic core
near the face of the cell layer. On the rest of the cone the given
smooth remainder determines the equation, including up to the axis. -/
theorem StationCellFaceJets.field {I : Band} {X : ℝ → ℝ} {C : StationCellCore}
    {p : StationCellPoint} {m : ModeIndex} {d : ℕ} {y : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (h : StationCellFaceJets I X (C.potential p (angular m)) d y F)
    {b l t : ℝ} (hb : p.1.2.2.1 = b) (hl : l < t) (ht : t < b)
    (he : 0 < X I.A) (hr : X I.B ≤ b-l)
    {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    (hΩ : ∀ z : ℝ × ℝ, l ≤ z.1 → z.1+z.2 ≤ b → 0 ≤ z.2 → z ∈ Ω)
    {u v : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (hc : ∀ x ∈ Ioo (X I.A) (X I.B), ∀ᶠ s in 𝓝 (b-x),
      v (s,x) = C.part false ((p.1.2,x),s) ∧
      (1+x^2*u (s,x))/x^2 = C.part true ((p.1.2,x),s)) :
    ∃ Y, StationWaveField b t d (stationWavePotential id u v m) Y F := by
  obtain ⟨χ,hχ,hχc,_,hOne,hExtend⟩ := stationWavePatch ho hΩ
  let a := angular m
  let V := stationWavePotential id u v m
  let q (z : ℝ × ℝ) := χ z * (a*u z + v z)
  let Q (z : ℝ × ℝ) := a/z.2^2 + q z
  obtain ⟨hq,hqc⟩ := hExtend (fun z => a*u z + v z) ((contDiffOn_const.mul hu).add hv)
  have hSmooth (z : ℝ × ℝ) (hz : 0 < z.2) : ContDiffAt ℝ ∞ Q z := by
    have hA : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a/p.2^2) z :=
      contDiffAt_const.div (contDiffAt_snd.pow 2) (pow_ne_zero 2 hz.ne')
    exact hA.add hq.contDiffAt
  have hNear (z : ℝ × ℝ) (hlz : l ≤ z.1) (hbz : z.1+z.2 ≤ b) (hx : 0 < z.2) :
      V =ᶠ[𝓝 z] Q := by
    filter_upwards [hOne z hlz hbz hx.le,
      continuous_snd.continuousAt.eventually (lt_mem_nhds hx)] with w hw hwx
    have hw' : χ w = 1 := hw
    simp only [V,stationWavePotential,id,Q,q,a,hw',one_mul,
      stationWavePotential_principal _ _ _ (ne_of_gt hwx),add_assoc]
  have hJet (i : ℕ) (x : ℝ) (hx : x ∈ Ioo (X I.A) (X I.B)) :
      C.potential p (angular m) i x = stationWaveTime Q i (b-x,x) := by
    have hCone := hNear (b-x,x) (by dsimp; linarith only [hx.2,hr]) (by simp) (he.trans hx.1)
    have hLine : Tendsto (fun s : ℝ => (s,x)) (𝓝 (b-x)) (𝓝 (b-x,x)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    rw [StationCellCore.potential,hb]
    change _ = iteratedDeriv i (fun s => Q (s,x)) (b-x)
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [hc x hx,hCone.comp_tendsto hLine] with s hs heq
    change V (s,x) = Q (s,x) at heq
    rw [← heq,← hs.1,← hs.2]
    dsimp only [V,stationWavePotential,id]
    ring
  have hRec (j) (hj : j < d) (x : ℝ) :
      2 * deriv (F (j+1)) x + deriv (deriv (F j)) x =
        stationCellForce (fun i r => stationWaveTime Q i (b-r,r)) F j x := by
    rw [h.wave j hj x,stationCellForce,stationCellForce]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ Ioo (X I.A) (X I.B)
    · rw [hJet _ x hx]
    · have hi := (Nat.le_of_lt_succ i.isLt).trans hj.le
      simp only [image_eq_zero_of_notMem_tsupport (f := F i.val) (x := x) (fun h' =>
        hx ((h.regular i.val hi).2 h')),mul_zero]
  obtain ⟨W,g,hw,hg,hAxis,hOff,hTrace,hZero,hRes⟩ := stationWaveTaylor he hSmooth
    (fun i hi => (h.regular i hi).1) (fun i hi x hx =>
      image_eq_zero_of_notMem_tsupport (fun hx' => hx.not_ge ((h.regular i hi).2 hx').1.le)) hRec
  let f (z : ℝ × ℝ) := χ z * stationCellPhysicalSource b g z
  have hf : ContDiff ℝ (↑(d+2) : WithTop ℕ∞) f :=
    (hχ.of_le (by simp)).mul (stationCellZeroTime_joint hg hZero).2
  have hf₀ (z : ℝ × ℝ) (hz : z.2 < 0) : f z = 0 := by
    simp [f,stationCellPhysicalSource,stationCellZeroTime,hOff (z.1+z.2,z.2) (hz.trans he)]
  have hf₁ (z : ℝ × ℝ) (hz : b ≤ z.1+z.2) : f z = 0 := by
    simp [f,stationCellPhysicalSource,stationCellZeroTime,not_lt.mpr hz]
  obtain ⟨Z,hZ,hA,hF⟩ := stationRadialAdvanced m.degree (hl.trans ht) hf hχc.mul_right
    (hq.of_le (by simp)) hqc hf₀ hf₁
  refine ⟨fun z => W z - Z z,stationWaveField_of_advanced hl hw hAxis
    (fun x _ i hi => hTrace i hi x) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun z hz hz' hx =>
      ((hSmooth z hx).congr_of_eventuallyEq (hNear z hz.le hz' hx)).of_le (by simp)
  · exact fun z hz hz' hx => (hZ z hz.le (by linarith only [hz,hz']) hx).1
  · intro z hz hz' hx
    have hV : V z = Q z := (hNear z hz.le hz'.le hx).eq_of_nhds
    have hEq : stationWaveResidual Q Z z = f z :=
      (hZ z hz.le (by linarith only [hz,hz']) hx).2
    have hχz : χ z = 1 := (hOne z hz.le hz'.le hx.le).eq_of_nhds
    have hEq' : stationWaveResidual Q Z z = stationWaveResidual Q W z := by
      rw [hEq,hRes]
      simp [f,hχz,stationCellPhysicalSource,stationCellZeroTime,hz',stationCellShear]
    change stationWaveResidual V Z z = stationWaveResidual V W z
    simpa only [stationWaveResidual,hV] using hEq'
  · exact fun s hs i hi => hA s (hl.le.trans hs.1) i (hi.trans (Nat.le_succ _))
  · intro x hx i hi
    exact hF (b-x,x) (by dsimp; linarith only [hl,hx.2]) (by simp) hx.1.le i (by omega)

end QG.Scalar.Measurements.Stations
