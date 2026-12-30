import QG.Scalar.Measurements.Survey.Apparatus.PilotAutonomousRoot
import QG.Scalar.Scattering.Collision.Generators.BoundedInteraction
import QG.Spectral.Translations

/-! The actual bounded-perturbation evolution has the autonomous form law. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Recognition QG.Spectral
open QG.Scalar.Scattering.BoundedInteraction

variable {H : Hilbert}

private def spectralGroup (A : Spectrum H) : QG.Scalar.Scattering.BoundedInteraction.Group H where
  U t := unitaryPhase A (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  add s t v := by
    change A.bounded (wave s) (A.bounded (wave t) v) = A.bounded (wave (s + t)) v
    rw [boundedMul A (waveBB s) (waveBB t), waveAdd]
  continuous v := by
    change Continuous fun t => A.bounded (wave t) v
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine boundedTendsto A waveBB (waveBB t) v (C := 1) ?_ ?_
    · exact Eventually.of_forall fun t => ae_of_all _ fun e => (waveNorm t e).le
    · exact ae_of_all _ fun e =>
        (show Continuous (fun t => wave t e) by unfold wave; fun_prop).tendsto t

theorem pilotSpectralWait_joint (A : Spectrum H) (hbar : ℝ) :
    Continuous (fun y : ℝ × H.E => QG.Oscillator.waitUnitary hbar A y.1 y.2) := by
  have h := (spectralGroup A).continuous_joint.comp
    ((continuous_fst.neg.div_const hbar).prodMk continuous_snd)
  refine h.congr fun y => ?_
  rw [QG.Oscillator.waitUnitary_character]
  rfl

private theorem spectralGroup_stone (A : Spectrum H) : Stone A (spectralGroup A).U :=
  stoneOfGroup A fun _ _ => rfl

/-- The very spectrum of the bounded-interaction evolution supplies the
same operator graph as the strict autonomous resolvent construction. Its
physical time Duhamel identity uses the original bare energy law. -/
theorem pilotAutonomous_duhamel (A : Spectrum H) (hA : A.nonnegative)
    (V : Op H) (hV : 0 ≤ V) :
    ∃ B : Spectrum H, B.nonnegative ∧
      (∀ v w, Graph B.operator v w ↔ Graph A.operator v (w - V v)) ∧
      ∀ (hbar : ℝ) (_ : 0 < hbar) t (v : H.E),
        let W := QG.Oscillator.waitUnitary hbar A
        let U := QG.Oscillator.waitUnitary hbar B
        U t v = W t v + (-Complex.I / hbar) • (∫ s in 0..t, W (t-s) (V (U s v))) := by
  let G := spectralGroup A
  have hVa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hV).isSelfAdjoint
  obtain ⟨B, hStone, hShift⟩ := G.exists_perturbedSpectrum (spectralGroup_stone A) hVa
  have hB : B.nonnegative := (nonnegative_iff B).mpr (by
    intro v w hw
    have hb := (nonnegative_iff A).mp hA _ _ ((hShift v w).mp hw)
    have hv := (ContinuousLinearMap.nonneg_iff_isPositive.mp hV).re_inner_nonneg_right v
    rw [inner_sub_right, Complex.sub_re] at hb
    exact hv.trans (sub_nonneg.mp hb))
  refine ⟨B, hB, hShift, ?_⟩
  intro hbar hh t v
  let a : ℝ := -1 / hbar
  let W := QG.Oscillator.waitUnitary hbar A
  let U := QG.Oscillator.waitUnitary hbar B
  have hW (s : ℝ) (w : H.E) : G.U (a*s) w = W s w := by
    rw [QG.Oscillator.waitUnitary_character, show a*s = -s/hbar by dsimp [a]; ring]
    rfl
  have hU (s : ℝ) (w : H.E) : G.orbit V (a*s) w = U s w := by
    rw [← G.perturb_apply V hVa, hStone.1, QG.Oscillator.waitUnitary_character,
      show a*s = -s/hbar by dsimp [a]; ring]
    rfl
  let f (q : ℝ) := G.U (a*t-q) (Complex.I • V (G.orbit V q v))
  have h := G.orbit_duhamel V (a*t) v
  change G.orbit V (a*t) v = G.U (a*t) v + ∫ q in 0..a*t, f q at h
  rw [hU, hW, show (0 : ℝ) = a*0 by ring, ← intervalIntegral.smul_integral_comp_mul_left] at h
  have he (s : ℝ) : f (a*s) = Complex.I • W (t-s) (V (U s v)) := by
    dsimp only [f]
    rw [show a*t-a*s = a*(t-s) by ring, hU, hW, map_smul]
  simp_rw [he] at h
  rw [intervalIntegral.integral_smul, ← Complex.coe_smul, ← mul_smul] at h
  have ha : (a : ℂ) * Complex.I = -Complex.I / (hbar : ℂ) := by
    dsimp [a]
    push_cast
    ring
  rw [ha] at h
  exact h

end QG.Scalar.Laboratory.NativePilotAdmission
