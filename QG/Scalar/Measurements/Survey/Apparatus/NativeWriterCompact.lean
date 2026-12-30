import QG.Scalar.Measurements.Survey.Apparatus.NativeReceiverCompact

/-! Fixed-design native convergence on the actual canonical writer. -/

noncomputable section

namespace QG.Scalar.Laboratory.NativeWriterCompact

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null
open QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (envelope)
open QG.Scalar.Laboratory.NativeReceiverCompact

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

/-- The pulse already vanishes outside its certified support. Consequently
the writer's installed cutoff envelope is continuous in operator norm. -/
theorem writer_drive_continuous (W : Writer w S P A E β L C) : Continuous W.F := by
  have hpulse : pulse W.h W.σ := W.length.2.2.1
  let B : Op W.lab.H := ∑ j, (1 + W.V j)
  have hF : W.F = fun t => (c.hbar / L * W.h (t / L - 2 * W.σ)) • B := by
    rw [W.program]
    funext t
    by_cases ht : |t / L - 2 * W.σ| ≤ W.σ
    · simp [envelope, ht, B]
    · have hzero : W.h (t / L - 2 * W.σ) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => ht (abs_le.mpr (hpulse.2.2.1 hm)))
      simp [envelope, ht, hzero]
  rw [hF]
  have hh : Continuous W.h := (hpulse.2.1 0).continuous
  exact (continuous_const.mul (hh.comp ((continuous_id.div_const L).sub continuous_const))).smul
    continuous_const

/-- The supplied native writer drive converges on each input column of its
full installed apparatus, uniformly at all stops of the fixed write. -/
theorem writer_strong (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (W : Writer w S P A E β L C) (drive : NativeStation.Writer.Drive W) :
    NativeStation.Writer.Strong W drive := by
  intro v ε hε
  exact driven_eventuallyBoth_of_continuous fit drive W.actual
    (writer_drive_continuous W).continuousOn v hε


end QG.Scalar.Laboratory.NativeWriterCompact
