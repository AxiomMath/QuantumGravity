import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait

/-! Exact physical exit and its Weyl phase when peeling a closing pulse. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Scalar.Fields

variable {c : Constants} {x : Realized c}

private def physicalKickAmplitude (c : Constants) (L b : ℝ) (z : Label) : Amp :=
  L • dilate L (amplitude c.hbar (b • z))

private theorem physicalKickAmplitude_valid {L : ℝ} (hL : 0 < L) (b : ℝ) (z : Label) :
    Amplitude (physicalKickAmplitude c L b z) :=
  line_valid (dilate_valid hL (amplitude_valid c.quantum (b • z))) L

private theorem physicalKickAmplitude_merge (c : Constants) (L b : ℝ) (z a : Label) :
    physicalKickAmplitude c L b (z - a) + physicalKickAmplitude c L b a =
      physicalKickAmplitude c L b z := by
  funext k i
  simp only [physicalKickAmplitude, amplitude_smul_label, amplitude_sub_label, dilate,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  ring

private theorem physicalKickAmplitude_zero (c : Constants) (L b : ℝ) {z : Label}
    (hz : amplitude c.hbar z = 0) : physicalKickAmplitude c L b z = 0 := by
  funext k i
  simp [physicalKickAmplitude, amplitude_smul_label, hz, dilate]

private theorem physical_kick_zero (w : Field x) (v : x.H.E) : w.W 0 v = v := by
  have h := (w.physical 0 zero_amplitude).1 0 v
  change w.W ((0 : ℝ) • (0 : Amp)) v = (w.Φ 0).bounded (wave 0) v at h
  simpa only [smul_zero, waveZero, boundedOne] using h

private theorem physical_wait_zero (v : x.H.E) : x.wait 0 v = v := by
  rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]

private theorem run_foldl_seed (w : Field x) (L : ℝ) (d : History) (P : Unitary x.H x.H) :
    d.foldl (fun U e =>
      (U.trans (w.W (L • dilate L (amplitude c.hbar e.1)))).trans (x.wait (L * e.2))) P =
      P.trans (run w L d) := by
  unfold run
  induction d generalizing P with
  | nil => simp
  | cons a tail ih =>
    rw [List.foldl_cons, List.foldl_cons,
      ih ((P.trans (w.W (L • dilate L (amplitude c.hbar a.1)))).trans (x.wait (L * a.2))),
      ih (((LinearIsometryEquiv.refl ℂ x.H.E).trans
        (w.W (L • dilate L (amplitude c.hbar a.1)))).trans (x.wait (L * a.2)))]
    ext v
    rfl

/-- Concatenation acts in chronological order on the physical input. -/
theorem closingList_exit_append (w : Field x) (d e : History) (L b : ℝ) (v : x.H.E) :
    exitRun w (d ++ e) L b v = exitRun w e L b (exitRun w d L b v) := by
  unfold exitRun
  rw [scaled, List.map_append]
  unfold run
  rw [List.foldl_append]
  exact DFunLike.congr_fun (run_foldl_seed w L (scaled b e) (run w L (scaled b d))) v

private theorem closingList_exit_cons (w : Field x) (z : Label) (t : ℝ) (d : History)
    (L b : ℝ) (v : x.H.E) :
    exitRun w ((z, t) :: d) L b v =
      exitRun w d L b (x.wait (L * t) (w.W (physicalKickAmplitude c L b z) v)) := by
  exact closingList_exit_append w [(z, t)] d L b v

/-- The real phase acquired by splitting the next kick at the same date. -/
def closingListWeylAngle (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (L b : ℝ) : ℝ :=
  -(pairAmp (physicalKickAmplitude c L b (u - cancelPulse c T z hz))
    (physicalKickAmplitude c L b (cancelPulse c T z hz))).im

/-- The pulse followed by the remainder equals the original physical exit times
one explicit scalar phase, which does not depend on the incident vector. -/
theorem closingList_exit_peel (w : Field x) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    {L : ℝ} (hL : 0 < L) (b : ℝ) (v : x.H.E) :
    exitRun w (closingRest c T z hz u t tail) L b (exitRun w (closingPulse c T z hz) L b v) =
      cis (closingListWeylAngle c T z hz u L b) • exitRun w ((z, T) :: (u, t) :: tail) L b v := by
  rw [closingRest, closingPulse, closingList_exit_cons w (u - cancelPulse c T z hz) t,
    closingList_exit_cons w z T, closingList_exit_cons w (cancelPulse c T z hz) 0,
    closingList_exit_cons w z T, closingList_exit_cons w u t]
  change exitRun w tail L b
      (x.wait (L * t) (w.W _ (x.wait (L * 0) (w.W _ (x.wait (L * T) (w.W _ v)))))) = _
  rw [mul_zero, physical_wait_zero, QG.Scalar.Laboratory.fixed_mark_weyl w
    (physicalKickAmplitude_valid hL b _) (physicalKickAmplitude_valid hL b _),
    physicalKickAmplitude_merge, map_smul, map_smul]
  simp only [ordinaryPhase, cis, closingListWeylAngle, Complex.ofReal_neg, mul_neg, neg_mul]

theorem closingList_exit_nil (w : Field x) (L b : ℝ) (v : x.H.E) :
    exitRun w [] L b v = v := rfl

theorem closingList_exit_singleton (w : Field x) {z : Label} {t : ℝ}
    (hd : closing c [(z, t)]) (L b : ℝ) (v : x.H.E) :
    exitRun w [(z, t)] L b v = x.wait (L * t) v := by
  rw [closingList_exit_cons, closingList_exit_nil,
    physicalKickAmplitude_zero c L b (closing_singleton_amplitude_zero hd), physical_kick_zero]

theorem closingList_exit_idlePulse (w : Field x) {z : Label} {t : ℝ}
    (hz : Annular (amplitude c.hbar z)) (hz₀ : amplitude c.hbar z = 0)
    (L b : ℝ) (v : x.H.E) :
    exitRun w (closingPulse c t z hz) L b v = x.wait (L * t) v := by
  have hcancel : amplitude c.hbar (cancelPulse c t z hz) = 0 := by
    rw [cancelPulse_amplitude, hz₀]
    funext k i
    simp [freeFlight]
  rw [closingPulse, closingList_exit_cons, closingList_exit_cons, closingList_exit_nil,
    physicalKickAmplitude_zero c L b hz₀, physicalKickAmplitude_zero c L b hcancel,
    physical_kick_zero, physical_kick_zero, mul_zero, physical_wait_zero]

end QG.Scalar.Dynamics.Radiation
