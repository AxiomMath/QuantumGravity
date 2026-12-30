import QG.Scalar.Measurements.Stations.Waves.StationWaveProbePath
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow

/-! The radial load of a windowed Ward component and its time derivative. -/

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private probePath_time_congr from QG.Scalar.Measurements.Stations.Waves.StationWaveProbePath
open private stationWaveTime_slice stationWaveTime_zero
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

theorem stationWardLoad {l b : ℝ} (hl : l < b) {χ : ℝ × ℝ → ℝ}
    (hχ : StationWaveWindow 0 l b χ)
    {W Z : ℝ × ℝ → ℝ}
    (regular : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → ContDiffAt ℝ 1 W p)
    (zero : ∀ t ∈ Icc 0 b, W (t,0) = 0)
    (matchAt : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 → W p = Z p) :
    ∃ P V : ℝ → Lp ℝ 2 (volume : Measure ℝ),
      Continuous P ∧ Continuous V ∧ (∀ t, HasDerivAt P (V t) t) ∧ P 0 = 0 ∧ P l = 0 ∧
      (∀ t, ⇑(P t) =ᵐ[volume] fun x => stationWaveLoad χ Z (t,x)) ∧
      (∀ t, ⇑(V t) =ᵐ[volume] fun x => if 0 < x then
        angularSliceDeriv (fun p => χ p * W p) (t,x) else 0) ∧
      ∀ t, ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → χ =ᶠ[𝓝 (t,x)] (fun _ => 1) →
        P t x = W (t,x) ∧ V t x = angularSliceDeriv W (t,x) := by
  let A (p : ℝ × ℝ) := χ p * W p
  let F := stationWaveTime A
  have hOff {p : ℝ × ℝ} (hp : p ∉ tsupport χ) : A =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
    change χ q = 0 at hq
    simp only [A, hq, zero_mul]
  have hAxis (t : ℝ) : A (t,0) = 0 := by
    by_cases ht : (t,0) ∈ tsupport χ
    · obtain ⟨ha, hlt, _⟩ := hχ.support (t,0) ht
      simp only [A, zero t ⟨ha.le, (hlt.trans hl).le⟩, mul_zero]
    · exact (hOff ht).eq_of_nhds
  have hRegular (p : ℝ × ℝ) (hr : 0 ≤ p.2) : ContDiffAt ℝ 1 A p := by
    by_cases hp : p ∈ tsupport χ
    · obtain ⟨ha, _, hb⟩ := hχ.support p hp
      exact ((hχ.smooth.of_le (by simp)).contDiffAt).mul (regular p ha.le hb.le hr)
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff hp)
  have hContinuous (j : ℕ) (hj : j ≤ 1) : ContinuousOn (F j) (univ ×ˢ Ici 0) := by
    intro p hp
    have hReg := (hRegular p hp.2).of_le
      (show (↑(0+j) : WithTop ℕ∞) ≤ 1 by exact_mod_cast (show 0+j ≤ 1 by simpa using hj))
    exact (stationWaveTime_regular j 0 hReg).continuousAt.continuousWithinAt
  have hJetAxis (j : ℕ) (t : ℝ) : F j (t,0) = 0 := by
    unfold F stationWaveTime
    rw [show (fun s : ℝ => A (s,(0:ℝ))) = fun _ => 0 from funext hAxis]
    simp
  have hJetOff (j : ℕ) (t x : ℝ) (hx : b < x) : F j (t,x) = 0 := by
    have hSupport : (t,x) ∉ tsupport χ := by
      intro hIn
      obtain ⟨ha, _, hb⟩ := hχ.support (t,x) hIn
      change 0 < t at ha
      change t+x < b at hb
      linarith
    simpa [F, stationWaveTime, iteratedDeriv_const] using probePath_time_congr j (hOff hSupport)
  have hDerivative (j : ℕ) (hj : j < 1) (t x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun s => F j (s,x)) (F (j+1) (t,x)) t := by
    have hj₀ : j = 0 := by omega
    subst j
    have hSlice := stationWaveTime_slice (j := 1) (hRegular (t,x) hx.le)
    simpa only [F, Nat.zero_add, stationWaveTime_zero, stationWaveTime, iteratedDeriv_one,
      iteratedDeriv_zero] using hSlice.differentiableAt_one.hasDerivAt
  obtain ⟨J, hJ⟩ := stationWavePath (I := univ) (R := b) (d := 1) isOpen_univ
    hContinuous (fun j _ t _ => hJetAxis j t) (fun j _ t _ => hJetOff j t)
    (fun j hj t _ => hDerivative j hj t)
  have hP := hJ 0 (Nat.zero_le _)
  have hV := hJ 1 le_rfl
  have hLoadAgreement (p : ℝ × ℝ) : stationWaveLoad χ W p = stationWaveLoad χ Z p := by
    by_cases hr : 0 < p.2
    · by_cases hp : p ∈ tsupport χ
      · obtain ⟨ha, _, hb⟩ := hχ.support p hp
        simp only [stationWaveLoad, ite_eq_left hr, matchAt p ha.le hb.le hr]
      · simp only [stationWaveLoad, ite_eq_left hr, image_eq_zero_of_notMem_tsupport hp, zero_mul]
    · simp only [stationWaveLoad, ite_eq_right hr]
  have hLoad (t : ℝ) : ⇑(J 0 t) =ᵐ[volume] fun x => stationWaveLoad χ Z (t,x) := by
    have hValue : ⇑(J 0 t) =ᵐ[volume] fun x => stationWaveLoad χ W (t,x) := by
      simpa only [F, stationWaveTime_zero, stationWaveLoad, A] using hP.2.1 t (mem_univ _)
    exact hValue.trans (Eventually.of_forall fun x => hLoadAgreement (t,x))
  have hEnd (t : ℝ) (ht : ¬ (0 < t ∧ t < l)) : J 0 t = 0 := by
    apply Lp.ext
    filter_upwards [hLoad t, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hValue hZero
    have hχZero : χ (t,x) = 0 := image_eq_zero_of_notMem_tsupport fun hp =>
      ht ⟨(hχ.support (t,x) hp).1, (hχ.support (t,x) hp).2.1⟩
    change (0 : Lp ℝ 2 (volume : Measure ℝ)) x = 0 at hZero
    simp only [hValue, hZero, stationWaveLoad, hχZero, zero_mul, ite_self]
  have hTime (B : ℝ × ℝ → ℝ) : stationWaveTime B 1 = angularSliceDeriv B := by
    funext p
    simp only [stationWaveTime, iteratedDeriv_one, angularSliceDeriv]
  refine ⟨J 0, J 1, continuousOn_univ.mp hP.1, continuousOn_univ.mp hV.1,
    fun t => hP.2.2 Nat.zero_lt_one t (mem_univ _),
    hEnd 0 (fun h => (lt_irrefl 0) h.1), hEnd l (fun h => (lt_irrefl l) h.2),
    hLoad, ?_, ?_⟩
  · intro t
    simpa only [F, hTime, A] using hV.2.1 t (mem_univ _)
  · intro t
    filter_upwards [hP.2.1 t (mem_univ _), hV.2.1 t (mem_univ _)] with x hValue hTimeValue hx hOne
    have hAgree : A =ᶠ[𝓝 (t,x)] W := hOne.mono fun p hp => by
      change χ p = 1 at hp
      simp only [A, hp, one_mul]
    constructor
    · simpa only [F, stationWaveTime_zero, ite_eq_left hx, hAgree.eq_of_nhds] using hValue
    · simpa only [F, ite_eq_left hx, probePath_time_congr 1 hAgree, hTime] using hTimeValue

end QG.Scalar.Measurements.Stations
