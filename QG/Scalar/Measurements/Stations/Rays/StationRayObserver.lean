import QG.Scalar.Measurements.Stations.Rays.StationRayLink
import QG.Scalar.Measurements.Stations.Rays.StationRayStep
import QG.Scalar.Measurements.Stations.Rays.StationRayAdjoint
import QG.Scalar.Measurements.Stations.Waves.StationWaveBall
import QG.Scalar.Measurements.Area.Traces.RadialEnergy
import QG.Scalar.Measurements.Area.Traces.ModeRadial

/-! The regular wave whose observation pairing is the transposed lowering map. -/

noncomputable section

open Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open Area.Cone
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private stationWaveTime_succ stationWaveTime_zero
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private theorem stationRayObserver_time (F : ℝ × ℝ → ℝ) :
    stationWaveTime F 1 = angularSliceDeriv F := by
  simpa only [stationWaveTime_zero] using stationWaveTime_succ F 0

private theorem stationRayObserver_branch {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (d e a r : ℝ) :
    HasDerivAt (fun s => h ((d-s+e*r)/2)) (-deriv h ((d-a+e*r)/2)/2) a ∧
    HasDerivAt (fun s => h ((d-a+e*s)/2)) (e*deriv h ((d-a+e*r)/2)/2) r := by
  have hAt := (hh ((d-a+e*r)/2)).hasDerivAt
  constructor
  · have hLine := (((hasDerivAt_id' a).const_sub d).add_const (e*r)).div_const 2
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_neg, one_mul, mul_comm] using
      hAt.comp a hLine
  · have hLine := (((hasDerivAt_id' r).const_mul e).const_add (d-a)).div_const 2
    simpa only [Function.comp_def, div_eq_mul_inv, mul_one, mul_left_comm, mul_assoc] using hAt.comp r hLine

theorem stationRayObserver {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (n : ℕ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∃ Y : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Y ∧ (∀ a, Y (a,0) = 0) ∧
      (∀ a r : ℝ, 0 < r → stationWaveResidual
        (fun p => (n:ℝ)*(n+1)/p.2^2) Y (a,r) = 0) ∧
      StationRayLink t d h n (fun r => Y (0,r)) (fun r => stationWaveTime Y 1 (0,r)) ∧
      ∀ f : ℝ → ℝ, RadialEnergyData n f → (∀ r > d, f r = 0) →
        (∫ r in (0:ℝ)..d, f r * deriv (fun s => Y (d-s,s)) r) =
          ∫ r in (0:ℝ)..d, lowerAll n f r * deriv h r := by
  induction n with
  | zero =>
    let A (p : ℝ × ℝ) := (d-p.1+(1:ℝ)*p.2)/2
    let B (p : ℝ × ℝ) := (d-p.1+(-1:ℝ)*p.2)/2
    let Y (p : ℝ × ℝ) := h (A p) - h (B p)
    have hA : ContDiff ℝ ∞ A := by dsimp only [A]; fun_prop
    have hB : ContDiff ℝ ∞ B := by dsimp only [B]; fun_prop
    have hhd := hh.differentiable (by simp)
    have hAngular : angularSliceDeriv Y =
        fun p => -deriv h (A p)/2 - (-deriv h (B p)/2) := by
      funext p
      exact ((stationRayObserver_branch hhd d 1 p.1 p.2).1.fun_sub
        (stationRayObserver_branch hhd d (-1) p.1 p.2).1).deriv
    have hRadial : radialSliceDeriv Y =
        fun p => 1*deriv h (A p)/2 - (-1)*deriv h (B p)/2 := by
      funext p
      exact ((stationRayObserver_branch hhd d 1 p.1 p.2).2.fun_sub
        (stationRayObserver_branch hhd d (-1) p.1 p.2).2).deriv
    refine ⟨Y, (hh.comp hA).sub (hh.comp hB), fun a => by simp [Y, A, B], ?_, ?_, ?_⟩
    · intro a r _
      have hh₂ : ContDiff ℝ 2 h := hh.of_le (by simp)
      have hdd := hh₂.differentiable_deriv_two
      obtain ⟨hAt, hAr⟩ := stationRayObserver_branch hdd d 1 a r
      obtain ⟨hBt, hBr⟩ := stationRayObserver_branch hdd d (-1) a r
      have hTT : angularSliceDeriv (angularSliceDeriv Y) (a,r) =
          -(-deriv (deriv h) (A (a,r))/2)/2 - (-(-deriv (deriv h) (B (a,r))/2)/2) := by
        rw [hAngular]
        exact ((hAt.fun_neg.div_const 2).fun_sub (hBt.fun_neg.div_const 2)).deriv
      have hRR : radialSliceDeriv (radialSliceDeriv Y) (a,r) =
          1*(1*deriv (deriv h) (A (a,r))/2)/2 -
            (-1)*((-1)*deriv (deriv h) (B (a,r))/2)/2 := by
        rw [hRadial]
        exact (((hAr.const_mul 1).div_const 2).fun_sub ((hBr.const_mul (-1)).div_const 2)).deriv
      rw [stationWaveResidual, hTT, hRR]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      ring
    · change ∀ r > (0:ℝ), Y (0,r) = stationRayQ d h r ∧
        stationWaveTime Y 1 (0,r) = stationRayP d h r
      intro r _
      have hA₀ : A (0,r) = (d+r)/2 := by simp [A]
      have hB₀ : B (0,r) = (d-r)/2 := by simp [B, sub_eq_add_neg]
      refine ⟨by simp only [Y, stationRayQ, hA₀, hB₀], ?_⟩
      rw [stationRayObserver_time, hAngular]
      simp only [stationRayP, hA₀, hB₀]
      ring
    · intro f _ _
      have hTrace : (fun s => Y (d-s,s)) = fun s => h s - h 0 := by
        funext s
        have hAs : A (d-s,s) = s := by dsimp only [A]; ring
        have hBs : B (d-s,s) = 0 := by dsimp only [B]; ring
        simp only [Y, hAs, hBs]
      have hRead (r : ℝ) : deriv (fun s => h s - h 0) r = deriv h r :=
        ((hhd r).hasDerivAt.sub_const _).deriv
      simp only [hTrace, hRead, lowerAll]
  | succ n ih =>
    obtain ⟨Z, hZ, hz, hEqZ, hLink, hObserve⟩ := ih
    obtain ⟨Y, hY, hy, hEqY, hDeriv, hTrace⟩ := stationRayStep n hZ hz hEqZ
    refine ⟨Y, hY, hy, ?_, ?_, ?_⟩
    · simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using hEqY
    · change ∃ Q P : ℝ → ℝ, StationCutRegular t Q P ∧ StationRayLink t d h n Q P ∧
        ∀ r > (0:ℝ), -deriv Q r + ((n:ℝ)+1)*(Q r/r) = stationWaveTime Y 1 (0,r) ∧
          P r = -deriv (fun s => Y (0,s)) r - ((n:ℝ)+1)*(Y (0,r)/r)
      refine ⟨fun r => Z (0,r), fun r => stationWaveTime Z 1 (0,r), ?_, hLink, ?_⟩
      · have hCut : ContDiff ℝ ∞ (fun r => Z (0,r)) :=
          hZ.comp (contDiff_const.prodMk contDiff_id)
        have hZt := contDiffOn_univ.mp (seedUpper_sliceSmooth isOpen_univ hZ.contDiffOn).1
        refine ⟨fun r _ => (hCut.of_le (by simp)).contDiffAt, hz 0, ?_⟩
        rw [stationRayObserver_time, ← uIcc_of_le ht.le]
        exact (hZt.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      · intro r hr
        change -radialSliceDeriv Z (0,r) + ((n:ℝ)+1)*(Z (0,r)/r) = stationWaveTime Y 1 (0,r) ∧
          stationWaveTime Z 1 (0,r) = -radialSliceDeriv Y (0,r) - ((n:ℝ)+1)*(Y (0,r)/r)
        rw [stationRayObserver_time Y, stationRayObserver_time Z]
        exact ⟨(hDeriv 0 r hr).2.symm, by linarith only [(hDeriv 0 r hr).1]⟩
    · intro f hf hOff
      have hLine : ContDiff ℝ ∞ (fun r : ℝ => (d-r,r)) :=
        (contDiff_const.sub contDiff_id).prodMk contDiff_id
      have hLower : RadialEnergyData n (lower (n+1) f) := by
        simpa only [Nat.succ_sub_one] using hf.lower (Nat.succ_pos n)
      have hLowerOff (r : ℝ) (hr : d < r) := lower_zero_above (n+1) (Nat.succ_pos n) hd.le hOff hr
      exact (stationRayAdjoint (F := fun r => Y (d-r,r)) (G := fun r => Z (d-r,r))
        hd (Nat.succ_pos n) hf hOff (hY.comp hLine) (hZ.comp hLine)
        (fun r hr => by simpa only [Nat.cast_succ] using hTrace d r hr.1)).trans
        (hObserve (lower (n+1) f) hLower hLowerOff)

end QG.Scalar.Measurements.Stations
