import QG.Scalar.Measurements.Stations.Waves.StationWaveClosedTime
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-! The complex pair of odd Ward fields on an extended time-radius rectangle. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private theorem stationWavePair_deriv₂ {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun t => (f t : ℂ) + Complex.I * (g t : ℂ))) x =
      ((deriv (deriv f) x : ℝ) : ℂ) + Complex.I * ((deriv (deriv g) x : ℝ) : ℂ) := by
  have hOfReal {h : ℝ → ℝ} (hh : ContDiffAt ℝ 2 h x) :
      iteratedDeriv 2 (fun t => (h t : ℂ)) x = ((iteratedDeriv 2 h x : ℝ) : ℂ) := by
    have he := Complex.ofRealCLM.iteratedFDeriv_comp_left hh le_rfl
    exact congrArg (fun m : ℝ [×2]→L[ℝ] ℂ => m (fun _ => 1)) he
  have hfC : ContDiffAt ℝ 2 (fun t => (f t : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hf
  have hgC : ContDiffAt ℝ 2 (fun t => (g t : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hg
  have hPair : iteratedDeriv 2 (fun t => (f t : ℂ) + Complex.I * (g t : ℂ)) x =
      ((iteratedDeriv 2 f x : ℝ) : ℂ) + Complex.I * ((iteratedDeriv 2 g x : ℝ) : ℂ) := by
    rw [iteratedDeriv_fun_add hfC (contDiffAt_const.mul hgC),
      iteratedDeriv_const_mul Complex.I hgC, hOfReal hf, hOfReal hg]
  simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using hPair

theorem stationWaveTimePair {b l d : ℝ} (hl : 0 < l) (hlb : l < b)
    (hd : l+d ≤ 2*b) {u v : ℝ × ℝ → ℝ}
    {W : Label → ModeIndex → ℝ × ℝ → ℝ}
    (wave : StationWaveWard (2*b) (-b) u v W)
    (w z : Label) {m : ModeIndex} (hm : m.type = .odd) :
    let Y := fun p => (W w m p : ℂ) + Complex.I * (W z m p : ℂ)
    ContinuousOn Y (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d) ∧
    (∀ t ∈ Icc (0:ℝ) l, Y (t,0) = 0) ∧
    ∀ p ∈ Icc (0:ℝ) l ×ˢ Ioo (0:ℝ) d, ContDiffAt ℝ 2 Y p ∧
      deriv (deriv (fun r => Y (p.1,r))) p.2 =
        deriv (deriv (fun t => Y (t,p.2))) p.1 +
        (stationWavePotential id u v m p : ℂ) * Y p := by
  intro Y
  have hb : 0 < b := hl.trans hlb
  have hStart {t : ℝ} (ht : 0 ≤ t) : -b ≤ t := (neg_nonpos.mpr hb.le).trans ht
  have hCone {p : ℝ × ℝ} (ht : p.1 ≤ l) (hr : p.2 ≤ d) : p.1 + p.2 ≤ 2*b :=
    (add_le_add ht hr).trans hd
  have hRealContinuous (j : Label) : ContinuousOn (W j m) (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    rcases hp.2.1.eq_or_lt with hZero | hPos
    · have ht : p.1 ∈ Icc (-b) (2*b) :=
        ⟨hStart hp.1.1, hp.1.2.trans (by linarith only [hlb, hb])⟩
      have hAxis := ((wave j m hm).axis p.1 ht 0 le_rfl).1
      rw [stationWaveTime_zero] at hAxis
      rw [show p = (p.1,0) from Prod.ext rfl hZero.symm]
      exact hAxis.continuousAt
    · exact ((wave j m hm).regular p (hStart hp.1.1) (hCone hp.1.2 hp.2.2) hPos).continuousAt
  refine ⟨(Complex.continuous_ofReal.comp_continuousOn (hRealContinuous w)).add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hRealContinuous z))),
    ?_, ?_⟩
  · intro t ht
    simp only [Y, (wave.closedTime hl hlb w hm).2 t ht, (wave.closedTime hl hlb z hm).2 t ht,
      Complex.ofReal_zero, mul_zero, add_zero]
  · intro p hp
    have ht : -b ≤ p.1 := hStart hp.1.1
    have htx : p.1 + p.2 ≤ 2*b := hCone hp.1.2 hp.2.2.le
    have hReg (j : Label) : ContDiffAt ℝ 2 (W j m) p :=
      (wave j m hm).regular p ht htx hp.2.1
    refine ⟨(Complex.ofRealCLM.contDiff.contDiffAt.comp p (hReg w)).add
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hReg z))), ?_⟩
    have hRadial (j : Label) : ContDiffAt ℝ 2 (fun r => W j m (p.1,r)) p.2 :=
      (hReg j).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
    have hTime (j : Label) : ContDiffAt ℝ 2 (fun t => W j m (t,p.2)) p.1 :=
      (hReg j).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    have hEquation (j : Label) : deriv (deriv (fun r => W j m (p.1,r))) p.2 =
        deriv (deriv (fun t => W j m (t,p.2))) p.1 + stationWavePotential id u v m p * W j m p := by
      have he := (wave j m hm).equation p ht htx hp.2.1 0 le_rfl
      rw [stationWaveTime_zero] at he
      change deriv (deriv (fun t => W j m (t,p.2))) p.1 -
        deriv (deriv (fun r => W j m (p.1,r))) p.2 +
        stationWavePotential id u v m p * W j m p = 0 at he
      linarith only [he]
    change deriv (deriv (fun r => (W w m (p.1,r) : ℂ) + Complex.I * (W z m (p.1,r) : ℂ))) p.2 =
      deriv (deriv (fun t => (W w m (t,p.2) : ℂ) + Complex.I * (W z m (t,p.2) : ℂ))) p.1 +
      (stationWavePotential id u v m p : ℂ) * Y p
    rw [stationWavePair_deriv₂ (hRadial w) (hRadial z),
      stationWavePair_deriv₂ (hTime w) (hTime z), hEquation w, hEquation z]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Y]
    ring

end QG.Scalar.Measurements.Stations
