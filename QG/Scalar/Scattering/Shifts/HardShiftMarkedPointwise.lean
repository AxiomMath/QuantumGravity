import QG.Scalar.Scattering.Shifts.HardShiftChartInverse
import QG.Scalar.Scattering.Shifts.HardShiftSampleBound
import QG.Scalar.Scattering.Shifts.HardShiftSoft
import QG.Scalar.Scattering.Shifts.HardShiftFreeSample
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

/-! Phase-uniform pointwise square control of the actual separately
marked section and its two free-time limits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cis_norm from QG.Scalar.Scattering.Shifts.HardShiftFreeSample
open private measurable_shiftFour measurable_shiftTotal measurable_shiftRadius
  from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

def hardShiftFreePhase (c : Constants) (t : ℝ) (k : Shell 3) (i : Fin 2) (z : Sample) : ℂ :=
  cis (t * (energy k - (shifted c k i z.1).1) / c.hbar)

theorem measurable_hardShiftFreePhase (c : Constants) (t : ℝ) (i : Fin 2) :
    Measurable (fun z : Shell 3 × Sample => hardShiftFreePhase c t z.1 i z.2) := by
  have hP : Measurable (fun z : Shell 3 × Sample => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hS := (measurable_shiftFour c i).comp hP
  have hT : Measurable (total (n := 3)) := measurable_shiftTotal
  have hE : Measurable (fun z : Shell 3 × Sample => energy z.1) := hT.fst.comp measurable_fst
  have ha : Measurable cis := by unfold cis; fun_prop
  exact ha.comp ((measurable_const.mul (hE.sub hS.fst)).div measurable_const)

def hardShiftRowSquare (c : Constants) (k : Shell 3) (i : Fin 2) (u : Sector 2) : ℝ≥0∞ :=
  ∫⁻ z, hardShiftSpinSquare u (incoming c k i z.1 z.2) ∂hardShiftRowMeasure k

/-- A phase-multiplied version of the precise marked section, with an
optional upper lab-energy bound on the output. -/
def hardShiftFreeMarked (c : Constants) (B D t : ℝ) (u : Sector 2) : Sector 3 :=
  fun k a =>
    if massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D then
      ((-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k) : ℝ) : ℂ) *
        ∑ i : Fin 2, (soft k i (a 2) : ℂ) *
          ∫ z, hardShiftFreePhase c t k i z *
            sample c k i (fun j => a j.castSucc) u z ∂sampleMeasure
    else 0

set_option maxHeartbeats 1200000 in
theorem hardShiftFreeSample_pointwise (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) (t : ℝ)
    (i : Fin 2) (a : Spins 2) {u : Sector 2} (hu : ∀ j, Measurable (fun p => u p j))
    (hs : ∀ p, SpinScreened p (u p)) :
    (ENNReal.ofReal (‖∫ z, hardShiftFreePhase c t k i z * sample c k i a u z ∂sampleMeasure‖ ^ 2) ≤
      hardShiftRowSquare c k i u) ∧
      (hardShiftRowSquare c k i u < ⊤ →
        Integrable (fun z => hardShiftFreePhase c t k i z * sample c k i a u z) sampleMeasure) := by
  have hP := future_total_of_massShell hk
  have hq := hardShiftMask_complement_cone c hB hsmall hk hm
  obtain ⟨n,hn⟩ := exists_hardShiftTriple_eq hP hq
  have hz : Measurable (hardShiftFreePhase c t k i) := by
    have hmap : Measurable (fun z : Sample => (k,z)) := measurable_const.prodMk measurable_id
    have hphase := (measurable_hardShiftFreePhase c t i).comp hmap
    simpa only [Function.comp_def] using hphase
  have hb := hardShiftChart_sampleBounds c hB hsmall hP hq n i a u hu hs
    (phase := hardShiftFreePhase c t k i) hz
    (fun z => (hardShift_cis_norm _).le)
    (hn.symm ▸ hk) (hn.symm ▸ hm)
  simpa only [hn, hardShiftRowSquare] using hb

theorem hardShiftFreePhase_zero (c : Constants) (k : Shell 3) (i : Fin 2) (z : Sample) :
    hardShiftFreePhase c 0 k i z = 1 := by
  simp [hardShiftFreePhase, cis]

theorem hardShiftFreeMarked_tendsto_pointwise (c : Constants) {B D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass / 2) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (k : Shell 3) (a : Spins 3)
    (hrow : massShell k → hardShiftMask c B (arguments k) ≠ 0 → energy k ≤ D →
      ∀ i, hardShiftRowSquare c k i u < ⊤) :
    Tendsto (fun t => hardShiftFreeMarked c B D t u k a) (cocompact ℝ) (𝓝 0) := by
  by_cases h : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D
  · have hterm (i : Fin 2) :
      Tendsto (fun t => ∫ z, hardShiftFreePhase c t k i z *
        sample c k i (fun j => a j.castSucc) u z ∂sampleMeasure) (cocompact ℝ) (𝓝 0) := by
      have hI := (hardShiftFreeSample_pointwise c hB hsmall h.1 h.2.1 0 i
        (fun j => a j.castSucc) hu hs).2 (hrow h.1 h.2.1 h.2.2 i)
      simp only [hardShiftFreePhase_zero, one_mul] at hI
      exact hardShift_tendsto_freeSample c k i _ u (h.1.1 2) hI
    have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
      (hterm i).const_mul (soft k i (a 2) : ℂ))
    simpa only [hardShiftFreeMarked, ite_eq_left h, mul_zero, Finset.sum_const_zero] using
      hsum.const_mul ((-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k) : ℝ) : ℂ)
  · simp only [hardShiftFreeMarked, ite_eq_right h]
    exact tendsto_const_nhds

end QG.Scalar.Scattering
