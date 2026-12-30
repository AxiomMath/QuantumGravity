import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! Subtracting a matching advanced field on the closed station cone. -/

open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_angular_regular stationWaveTime_slice
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private theorem stationWaveResidual_regular {V Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (d : ℕ) (hV : ContDiffAt ℝ (↑d : WithTop ℕ∞) V p)
    (hY : ContDiffAt ℝ (↑(d+2) : WithTop ℕ∞) Y p) :
    ContDiffAt ℝ (↑d : WithTop ℕ∞) (stationWaveResidual V Y) p := by
  have htime := stationWaveTime_angular_regular d (stationWaveTime_angular_regular (d+1) hY)
  have hradial := radialSliceDeriv_contDiffAt (m := d) (radialSliceDeriv_contDiffAt (m := d+1) hY)
  have hy := hY.of_le (by exact_mod_cast Nat.le_add_right d 2 :
    (↑d : WithTop ℕ∞) ≤ ↑(d+2))
  exact (htime.sub hradial).add (hV.mul hy)

private theorem stationWaveResidual_sub {V W Z : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hW : ContDiffAt ℝ 2 W p) (hZ : ContDiffAt ℝ 2 Z p) :
    stationWaveResidual V (fun q => W q - Z q) p =
      stationWaveResidual V W p - stationWaveResidual V Z p := by
  have htime : angularSliceDeriv (angularSliceDeriv (fun q => W q - Z q)) p =
      angularSliceDeriv (angularSliceDeriv W) p - angularSliceDeriv (angularSliceDeriv Z) p := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, angularSliceDeriv] using
      iteratedDeriv_fun_sub (stationWaveTime_slice (j := 2) hW) (stationWaveTime_slice (j := 2) hZ)
  have hWrad : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun r => W (p.1,r)) p.2 :=
    hW.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hZrad : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun r => Z (p.1,r)) p.2 :=
    hZ.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hradial : radialSliceDeriv (radialSliceDeriv (fun q => W q - Z q)) p =
      radialSliceDeriv (radialSliceDeriv W) p - radialSliceDeriv (radialSliceDeriv Z) p := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, radialSliceDeriv] using
      iteratedDeriv_fun_sub hWrad hZrad
  simp only [stationWaveResidual, htime, hradial]
  ring

/-- A field with matching advanced residual and zero advanced traces gives a
homogeneous solution with the original traces on the closed cone. -/
theorem stationWaveField_of_advanced {b t l : ℝ} (hlt : l < t) {d : ℕ}
    {V W Z : ℝ × ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hw : ContDiff ℝ ∞ W)
    (ha : ∀ s : ℝ, W =ᶠ[𝓝 (s,0)] (fun _ => 0))
    (hf : ∀ x ∈ Ioc 0 (b-t), ∀ i ≤ d, stationWaveTime W i (b-x,x) = F i x)
    (hv : ∀ p : ℝ × ℝ, l < p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ (↑d : WithTop ℕ∞) V p)
    (hz : ∀ p : ℝ × ℝ, l < p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ (↑(d+2) : WithTop ℕ∞) Z p)
    (he : ∀ p : ℝ × ℝ, l < p.1 → p.1+p.2 < b → 0 < p.2 →
      stationWaveResidual V Z p = stationWaveResidual V W p)
    (h0 : ∀ s ∈ Icc t b, ∀ i ≤ d,
      ContDiffAt ℝ 1 (stationWaveTime Z i) (s,0) ∧ stationWaveTime Z i (s,0) = 0)
    (ht : ∀ x ∈ Ioc 0 (b-t), ∀ i ≤ d, stationWaveTime Z i (b-x,x) = 0) :
    StationWaveField b t d V (fun p => W p - Z p) F := by
  let Y (p : ℝ × ℝ) := W p - Z p
  have hy (p : ℝ × ℝ) (hp : l < p.1) (hb : p.1+p.2 ≤ b) (hx : 0 < p.2) :
      ContDiffAt ℝ (↑(d+2) : WithTop ℕ∞) Y p :=
    (hw.contDiffAt.of_le (by simp)).sub (hz p hp hb hx)
  refine ⟨fun p hp hb hx => hy p (hlt.trans_le hp) hb hx, ?_, ?_, ?_⟩
  · intro p hp hb hx i hi
    have hl := hlt.trans_le hp
    let R := stationWaveResidual V Y
    have hR : ContDiffAt ℝ (↑d : WithTop ℕ∞) R p :=
      stationWaveResidual_regular d (hv p hl hb hx) (hy p hl hb hx)
    have hc : ContinuousAt (stationWaveTime R i) p :=
      (stationWaveTime_regular i 0 (hR.of_le (by simpa using hi))).continuousAt
    let J := Ioo l (b-p.2)
    have hEq : EqOn (fun u => R (u,p.2)) (fun _ : ℝ => 0) J := by
      intro u hu
      have hlt' : u+p.2 < b := lt_sub_iff_add_lt.mp hu.2
      have hz₂ := (hz (u,p.2) hu.1 hlt'.le hx).of_le
        (by exact_mod_cast Nat.le_add_left 2 d : (2 : WithTop ℕ∞) ≤ ↑(d+2))
      exact (stationWaveResidual_sub (V := V) (hw.contDiffAt.of_le (by simp)) hz₂).trans
        (sub_eq_zero.mpr (he (u,p.2) hu.1 hlt' hx).symm)
    have hs : p.1 ≤ b-p.2 := le_sub_iff_add_le.mpr hb
    have hclosure : p.1 ∈ closure J := by
      dsimp only [J]
      rw [closure_Ioo (hl.trans_le hs).ne]
      exact ⟨hl.le,hs⟩
    have hcSlice : ContinuousAt (fun u => stationWaveTime R i (u,p.2)) p.1 :=
      hc.comp (continuous_id.prodMk continuous_const).continuousAt
    apply hcSlice.continuousWithinAt.eq_const_of_mem_closure hclosure
    intro u hu
    simpa only [stationWaveTime, iteratedDeriv_const, ite_self] using
      hEq.iteratedDeriv_of_isOpen isOpen_Ioo i hu
  · intro s hs i hi
    obtain ⟨hc,hz₀⟩ := h0 s hs i hi
    have hNear : stationWaveTime Y i =ᶠ[𝓝 (s,0)] fun p => -stationWaveTime Z i p := by
      filter_upwards [(eventually_eventually_nhds.mpr (ha s))] with p hp
      have htime : Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) :=
        (continuous_id.prodMk continuous_const).continuousAt
      have hp' : W =ᶠ[𝓝 p] fun _ => 0 := hp
      have hEq : (fun u => Y (u,p.2)) =ᶠ[𝓝 p.1] fun u => -Z (u,p.2) :=
        (hp'.comp_tendsto htime).mono fun u hu => by
          change W (u,p.2) = 0 at hu
          change W (u,p.2) - Z (u,p.2) = -Z (u,p.2)
          rw [hu, zero_sub]
      exact (hEq.iteratedDeriv_eq i).trans (iteratedDeriv_fun_neg i _ _)
    exact ⟨hc.neg.congr_of_eventuallyEq hNear, hNear.eq_of_nhds.trans (by rw [hz₀, neg_zero])⟩
  · intro x hx i hi
    let p := (b-x,x)
    have htp : t ≤ p.1 := by
      dsimp only [p]
      linarith only [hx.2]
    have hbp : p.1+p.2 ≤ b := by simp [p]
    have hzSlice := stationWaveTime_slice (j := i) <|
      (hz p (hlt.trans_le htp) hbp hx.1).of_le
        (by exact_mod_cast hi.trans (Nat.le_add_right d 2))
    have hwSlice := stationWaveTime_slice (p := p) (j := i) (hw.contDiffAt.of_le (by simp))
    change stationWaveTime Y i p = F i x
    rw [show stationWaveTime Y i p = stationWaveTime W i p - stationWaveTime Z i p from
      iteratedDeriv_fun_sub hwSlice hzSlice]
    rw [hf x hx i hi, ht x hx i hi, sub_zero]


end QG.Scalar.Measurements.Stations
