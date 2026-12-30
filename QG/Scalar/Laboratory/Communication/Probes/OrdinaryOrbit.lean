import QG.Scalar.Fields.Operators.Ordinary
import QG.Spectral.Calculus
import QG.Scalar.Laboratory.Communication.Offers.ResetCoverage

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Fields QG.Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

theorem ordinary_orbit (S : Sectors H) {A : Spectrum H} {f : Amp} (hf : Amplitude f)
    (hA : Stone A (fun t => S.displacement (t • f)))
    {y : H.E} (hy : Graph A.operator S.vac y)
    {g : Amp} (hg : Amplitude g) :
    Graph A.operator (S.displacement g S.vac)
      (S.displacement g (y + (2 * (pairAmp g f).im) • S.vac)) := by
  let m : ℝ := 2 * (pairAmp g f).im
  have hPhase (t : ℝ) (v : H.E) :
      S.displacement (t • f) (S.displacement g v) =
        wave t m • S.displacement g (S.displacement (t • f) v) := by
    have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
    have hScalar : ordinaryPhase (t • f) g = wave t m * ordinaryPhase g (t • f) := by
      rw [ordinaryPhase_eq, ordinaryPhase_eq, wave, ← Complex.exp_add]
      congr 1
      change (pairAmp g ((t : ℂ) • f) - pairAmp ((t : ℂ) • f) g) / 2 =
        Complex.I * (t * (2 * (pairAmp g f).im) : ℝ) +
          (pairAmp ((t : ℂ) • f) g - pairAmp g ((t : ℂ) • f)) / 2
      simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal]
      push_cast
      linear_combination -(t : ℂ) * pair_skew g f
    rw [S.displacement_mul ht hg, S.displacement_mul hg ht, add_comm g (t • f),
      smul_smul, hScalar]
  have hCenter := centered_graph_of_weyl_phase hA (S.displacement g) m hPhase hy
  change Graph A.operator (S.displacement g S.vac) (S.displacement g (y + m • S.vac))
  rw [map_add, ← Complex.coe_smul m, map_smul, Complex.coe_smul]
  apply (Spectral.shiftGraph A (-m) _ _).mp
  simpa only [sub_eq_add_neg, neg_smul, add_neg_cancel_right] using hCenter

theorem expVec_graph (S : Sectors H) {A : Spectrum H}
    {g : Amp} (hg : Amplitude g) {y : H.E} (hy : Graph A.operator (S.displacement g S.vac) y) :
    Graph A.operator (S.expVec g) (Complex.exp (pairAmp g g / 2) • y) := by
  let s := Complex.exp (pairAmp g g / 2)
  have hScaled : Graph A.operator (s • S.displacement g S.vac) (s • y) :=
    graphMem.mpr (A.operator.graph.smul_mem s (graphMem.mp hy))
  have hInput : s • S.displacement g S.vac = S.expVec g := by
    dsimp only [s]
    rw [show S.displacement g S.vac = _ from S.displacement_vac hg, smul_smul,
      ← Complex.exp_add, show pairAmp g g / 2 + -pairAmp g g / 2 = 0 by ring,
      Complex.exp_zero, one_smul]
  rwa [hInput] at hScaled

end QG.Scalar.Measurements.Laboratory
