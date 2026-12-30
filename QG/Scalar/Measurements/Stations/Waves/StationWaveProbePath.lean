import QG.Scalar.Measurements.Stations.Waves.StationWavePath
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-! A localized homogeneous probe and its time derivative in radial L². -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_slice stationWaveTime_zero
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private theorem probePath_time_congr {A B : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (j : ℕ) (h : A =ᶠ[𝓝 p] B) : stationWaveTime A j p = stationWaveTime B j p := by
  have hSlice : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact (h.comp_tendsto hSlice).iteratedDeriv_eq j

theorem stationWaveProbePath {a l b : ℝ} (hl : l < b) {χ : ℝ × ℝ → ℝ}
    (hχ : StationWaveWindow a l b χ)
    {V W : ℝ × ℝ → ℝ} {k : ℕ → ℝ → ℝ} (hW : StationWaveField b a 0 V W k) :
    ∃ P U : ℝ → Lp ℝ 2 (volume : Measure ℝ),
      Continuous P ∧ Continuous U ∧ (∀ s, HasDerivAt P (U s) s) ∧
      (∀ s, ⇑(P s) =ᵐ[volume] fun x => stationWaveLoad χ W (s,x)) ∧
      ∀ s, ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → χ =ᶠ[𝓝 (s,x)] (fun _ => 1) →
        P s x = W (s,x) ∧ U s x = stationWaveTime W 1 (s,x) := by
  let A (p : ℝ × ℝ) := χ p * W p
  let F := stationWaveTime A
  have hOff {p : ℝ × ℝ} (hp : p ∉ tsupport χ) : A =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
    change χ q = 0 at hq
    simp only [A, hq, zero_mul]
  have hAxis (t : ℝ) : A (t,0) = 0 := by
    by_cases ht : (t,0) ∈ tsupport χ
    · obtain ⟨ha, hlt, _⟩ := hχ.support (t,0) ht
      have hZero := (hW.axis t ⟨ha.le, (hlt.trans hl).le⟩ 0 le_rfl).2
      simp only [stationWaveTime_zero] at hZero
      simp only [A, hZero, mul_zero]
    · exact (hOff ht).eq_of_nhds
  have hRegular (p : ℝ × ℝ) (hr : 0 ≤ p.2) : ContDiffAt ℝ 1 A p := by
    by_cases hp : p ∈ tsupport χ
    · obtain ⟨ha, hlt, hb⟩ := hχ.support p hp
      have hW₁ : ContDiffAt ℝ 1 W p := by
        rcases hr.eq_or_lt with hZero | hPos
        · rw [show p = (p.1,0) from Prod.ext rfl hZero.symm]
          simpa only [stationWaveTime_zero] using
            (hW.axis p.1 ⟨ha.le, (hlt.trans hl).le⟩ 0 le_rfl).1
        · exact (hW.regular p ha.le hb.le hPos).of_le (by norm_num)
      exact ((hχ.smooth.of_le (by simp)).contDiffAt).mul hW₁
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff hp)
  have hContinuous (j : ℕ) (hj : j ≤ 1) :
      ContinuousOn (F j) (univ ×ˢ Ici 0) := by
    intro p hp
    have hReg := (hRegular p hp.2).of_le
      (show (↑(0+j) : WithTop ℕ∞) ≤ 1 by exact_mod_cast (show 0+j ≤ 1 by simpa using hj))
    exact (stationWaveTime_regular j 0 hReg).continuousAt.continuousWithinAt
  have hJetAxis (j : ℕ) (t : ℝ) : F j (t,0) = 0 := by
    unfold F stationWaveTime
    rw [show (fun s : ℝ => A (s,(0:ℝ))) = fun _ => 0 from funext hAxis]
    simp
  have hJetOff (j : ℕ) (t x : ℝ) (hx : b-a < x) : F j (t,x) = 0 := by
    have hSupport : (t,x) ∉ tsupport χ := by
      intro hIn
      obtain ⟨ha, _, hb⟩ := hχ.support (t,x) hIn
      change a < t at ha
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
  obtain ⟨J, hJ⟩ := stationWavePath (I := univ) (R := b-a) (d := 1) isOpen_univ
    hContinuous (fun j _ t _ => hJetAxis j t) (fun j _ t _ => hJetOff j t)
    (fun j hj t _ => hDerivative j hj t)
  have hP := hJ 0 (Nat.zero_le _)
  have hU := hJ 1 le_rfl
  refine ⟨J 0, J 1, continuousOn_univ.mp hP.1, continuousOn_univ.mp hU.1,
    fun s => hP.2.2 Nat.zero_lt_one s (mem_univ _), ?_, ?_⟩
  · intro s
    simpa only [F, stationWaveTime_zero, stationWaveLoad, A] using hP.2.1 s (mem_univ _)
  · intro s
    filter_upwards [hP.2.1 s (mem_univ _), hU.2.1 s (mem_univ _)] with x hValue hTime hx hOne
    have hAgree : A =ᶠ[𝓝 (s,x)] W := hOne.mono fun p hp => by
      change χ p = 1 at hp
      simp only [A, hp, one_mul]
    constructor
    · simpa only [F, stationWaveTime_zero, ite_eq_left hx, hAgree.eq_of_nhds] using hValue
    · simpa only [F, ite_eq_left hx, probePath_time_congr 1 hAgree] using hTime

end QG.Scalar.Measurements.Stations
