import QG.Scalar.Measurements.Stations.Cells.StationRadialDirections
import QG.Scalar.Measurements.Stations.Cells.StationRadialMoves

/-! Recover joint regularity from the two first-order characteristic identities. -/

open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero stationWaveTime_succ stationWaveTime_slice
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem stationRadial_effective {O : Set (ℝ × ℝ)} {d j k : ℕ}
    {Y h f q : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (↑d : WithTop ℕ∞) f)
    (hq : ContDiff ℝ (↑d : WithTop ℕ∞) q)
    (he : ∀ p, h p = f p - q p * Y p)
    (hs : ∀ x, ContDiff ℝ (↑d : WithTop ℕ∞) (fun t => Y (t,x)))
    (hj : j+k ≤ d)
    (hY : ∀ i ≤ j, ContDiffOn ℝ (↑k : WithTop ℕ∞) (stationWaveTime Y i) O) :
    ContDiffOn ℝ (↑k : WithTop ℕ∞) (stationWaveTime h j) O := by
  have hj' : (j : WithTop ℕ∞) ≤ d := by exact_mod_cast (show j ≤ d by omega)
  have hm : stationWaveTime h j = fun p => stationWaveTime f j p -
      ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) *
        stationWaveTime q i p * stationWaveTime Y (j-i) p := by
    funext p
    have h₁ := stationWaveTime_slice (p := p) (j := j) (hf.contDiffAt.of_le hj')
    have h₂ := stationWaveTime_slice (p := p) (j := j) (hq.contDiffAt.of_le hj')
    have h₃ := (hs p.2).contDiffAt (x := p.1) |>.of_le hj'
    simp only [stationWaveTime,he,iteratedDeriv_fun_sub h₁ (h₂.mul h₃),
      iteratedDeriv_fun_mul h₂ h₃]
  rw [hm]
  refine ContDiffOn.sub ?_ (ContDiffOn.sum fun i hi => ?_)
  · exact fun p _ => (stationWaveTime_regular j k (hf.contDiffAt.of_le
      (by exact_mod_cast (show k+j ≤ d by omega)))).contDiffWithinAt
  · have hi' := Finset.mem_range.mp hi
    refine (contDiffOn_const.mul ?_).mul (hY _ (Nat.sub_le _ _))
    exact fun p _ => (stationWaveTime_regular i k (hq.contDiffAt.of_le
      (by exact_mod_cast (show k+i ≤ d by omega)))).contDiffWithinAt

/-- Along the first characteristic the derivative costs one incoming jet.
Along the other characteristic its source uses two fewer time derivatives. -/
theorem stationRadialBootstrap {O : Set (ℝ × ℝ)} (ho : IsOpen O)
    (hx : ∀ p ∈ O, 0 < p.2) {a : ℝ} {d : ℕ} {Y h f q : ℝ × ℝ → ℝ}
    {Z : ℕ → ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (↑(d+2) : WithTop ℕ∞) f)
    (hq : ContDiff ℝ (↑(d+2) : WithTop ℕ∞) q)
    (he : ∀ p, h p = f p - q p * Y p)
    (hs : ∀ x, ContDiff ℝ (↑(d+2) : WithTop ℕ∞) (fun t => Y (t,x)))
    (hY : ∀ j ≤ d+2, Continuous (stationWaveTime Y j))
    (hZ : ∀ j ≤ d+1, ContinuousOn (Z j) O)
    (hT : ∀ j ≤ d, ∀ p ∈ O, HasDerivAt (fun s => Z j (s,p.2)) (Z (j+1) p) p.1)
    (hU : ∀ j ≤ d+1, ∀ p ∈ O,
      HasDerivAt (fun r => stationWaveTime Y j (p.1+(-1)*(r-p.2),r)) (-2*Z j p) p.2)
    (hV : ∀ j ≤ d, ∀ p ∈ O, HasDerivAt (fun r => Z j (p.1+1*(r-p.2),r))
      ((stationWaveTime h j p - a/p.2^2 * stationWaveTime Y j p)/2) p.2) :
    ContDiffOn ℝ (↑(d+2) : WithTop ℕ∞) Y O ∧
    (∀ j ≤ d+1, ∀ p ∈ O, HasDerivAt (fun r => stationWaveTime Y j (p.1,r))
      (stationWaveTime Y (j+1) p - 2*Z j p) p.2) ∧
    ∀ j ≤ d, ∀ p ∈ O, HasDerivAt (fun r => Z j (p.1,r))
      ((stationWaveTime h j p - a/p.2^2 * stationWaveTime Y j p)/2 - Z (j+1) p) p.2 := by
  have hTime (j) (hj : j ≤ d+1) (p : ℝ × ℝ) (_ : p ∈ O) :
      HasDerivAt (fun s => stationWaveTime Y j (s,p.2)) (stationWaveTime Y (j+1) p) p.1 := by
    simp only [stationWaveTime,iteratedDeriv_succ]
    exact ((hs p.2).differentiable_iteratedDeriv j
      (by exact_mod_cast (show j < d+2 by omega)) p.1).hasDerivAt
  have hFirst (k j : ℕ) (hj : j ≤ d+1)
      (ht : ContDiffOn ℝ (↑k : WithTop ℕ∞) (stationWaveTime Y (j+1)) O)
      (hz : ContDiffOn ℝ (↑k : WithTop ℕ∞) (Z j) O) :=
    stationRadialDirections ho (-1) ht (contDiffOn_const.mul hz) (hTime j hj) (hU j hj)
  have hSecond (k j : ℕ) (hj : j+k ≤ d)
      (ht : ContDiffOn ℝ (↑k : WithTop ℕ∞) (Z (j+1)) O)
      (hy : ∀ i ≤ j, ContDiffOn ℝ (↑k : WithTop ℕ∞) (stationWaveTime Y i) O) := by
    have hh := stationRadial_effective hf hq he hs (j := j) (k := k) (by omega) hy
    have hPot : ContDiffOn ℝ (↑k : WithTop ℕ∞) (fun p => a/p.2^2) O :=
      contDiffOn_const.div (contDiff_snd.contDiffOn.pow 2)
        (fun p hp => pow_ne_zero _ (hx p hp).ne')
    exact stationRadialDirections ho 1 ht ((hh.sub (hPot.mul (hy j le_rfl))).div_const 2)
      (hT j (by omega)) (hV j (by omega))
  have hReg (k : ℕ) :
      (∀ j, j+k ≤ d+2 → ContDiffOn ℝ (↑k : WithTop ℕ∞) (stationWaveTime Y j) O) ∧
      (∀ j, j+k ≤ d+1 → ContDiffOn ℝ (↑k : WithTop ℕ∞) (Z j) O) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,contDiffOn_zero,Nat.add_zero]
      exact ⟨fun j hj => (hY j hj).continuousOn,hZ⟩
    | succ k ih =>
      constructor
      · intro j hj
        exact (hFirst k j (by omega) (ih.1 (j+1) (by omega)) (ih.2 j (by omega))).1
      · intro j hj
        exact (hSecond k j (by omega) (ih.2 (j+1) (by omega))
          (fun i hi => ih.1 i (by omega))).1
  refine ⟨by simpa only [stationWaveTime_zero] using (hReg (d+2)).1 0 (by omega),?_,?_⟩
  · intro j hj p hp
    have hx' := (hFirst 0 j hj ((hReg 0).1 (j+1) (by omega))
      ((hReg 0).2 j (by omega))).2 p hp
    rwa [show -2*Z j p - -1*stationWaveTime Y (j+1) p =
      stationWaveTime Y (j+1) p - 2*Z j p by ring] at hx'
  · intro j hj p hp
    simpa only [one_mul] using (hSecond 0 j (by omega) ((hReg 0).2 (j+1) (by omega))
      (fun i hi => (hReg 0).1 i (by omega))).2 p hp

end QG.Scalar.Measurements.Stations
