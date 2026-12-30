import QG.Canonical.StationSources
import QG.Oscillator.Dynamics

/-! Restrict an installed physical flight to an actual subinterval. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Canonical.Stations QG.Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

theorem pilotWait_add (s t : ℝ) (v : x.H.E) :
    x.wait s (x.wait t v) = x.wait (s+t) v := x.D.S.wait_add s t v

theorem pilotWait_zero (v : x.H.E) : x.wait 0 v = v := by
  change x.D.S.act (.wait 0) v = v
  rw [x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]

theorem pilotWait_eq (t : ℝ) (v : x.H.E) :
    x.wait t v = QG.Oscillator.waitUnitary c.hbar x.D.energy t v := x.D.wait t v

/-- The literal installed propagator satisfies Duhamel between any two
physical dates of its prescribed interval, on its original input. -/
theorem pilotArm_subinterval (a : Arm w L) (j : Fin a.P) {s t : ℝ}
    (hs : s ∈ Icc (L*a.start) (L*a.stop)) (ht : t ∈ Icc (L*a.start) (L*a.stop))
    (v : x.H.E) :
    let f := fun r => x.wait (t-r) (a.H j r (a.U j r v))
    IntervalIntegrable f volume s t ∧
      a.U j t v = x.wait (t-s) (a.U j s v) + (-Complex.I/c.hbar) • (∫ r in s..t, f r) := by
  let d := L*a.start
  let f₀ (r : ℝ) := x.wait (d-r) (a.H j r (a.U j r v))
  let W := unitaryOp (x.wait (t-d))
  obtain ⟨hsI, hsEq⟩ := a.flight j s hs v
  obtain ⟨htI, htEq⟩ := a.flight j t ht v
  change IntervalIntegrable f₀ volume d s at hsI
  change IntervalIntegrable f₀ volume d t at htI
  have hI : IntervalIntegrable f₀ volume s t := hsI.symm.trans htI
  have hAt (r : ℝ) : W (f₀ r) = x.wait (t-r) (a.H j r (a.U j r v)) := by
    change x.wait (t-d) (x.wait (d-r) _) = _
    rw [pilotWait_add, show t-d+(d-r) = t-r by ring]
  have hF : x.wait (d-t) (a.U j t v) = x.wait (d-s) (a.U j s v) +
      (-Complex.I/c.hbar) • ∫ r in s..t, f₀ r := by
    change x.wait (d-t) (a.U j t v) = v + _ • ∫ r in d..t, f₀ r at htEq
    change x.wait (d-s) (a.U j s v) = v + _ • ∫ r in d..s, f₀ r at hsEq
    rw [htEq, hsEq, ← intervalIntegral.integral_interval_sub_left htI hsI, smul_sub]
    abel
  have hMapped := congrArg W hF
  rw [map_add, map_smul, ← W.intervalIntegral_comp_comm hI] at hMapped
  simp only [hAt] at hMapped
  change x.wait (t-d) (x.wait (d-t) (a.U j t v)) =
    x.wait (t-d) (x.wait (d-s) (a.U j s v)) + _ at hMapped
  rw [pilotWait_add, pilotWait_add, show t-d+(d-t) = 0 by ring,
    show t-d+(d-s) = t-s by ring, pilotWait_zero] at hMapped
  exact ⟨⟨by simpa only [MeasureTheory.IntegrableOn, Function.comp_def, hAt] using W.integrable_comp hI.1,
    by simpa only [MeasureTheory.IntegrableOn, Function.comp_def, hAt] using W.integrable_comp hI.2⟩, hMapped⟩

end QG.Scalar.Laboratory.NativePilotAdmission
