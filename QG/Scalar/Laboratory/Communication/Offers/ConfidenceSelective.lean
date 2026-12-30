import QG.Scalar.Laboratory.Communication.Offers.ConfidenceProjection
import QG.Scalar.BlackHoles.Records.Memory.Processing

/-! The probability of the terminal event on the all-success path uses
only the terminal event and untested dated clock failures. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing Recognition Witness QG.Scalar.Records MeasureTheory
open scoped InnerProductSpace Classical

private def endDate : {m : ℕ} → (Fin m → ℝ) → ℝ → ℝ
  | 0, _, t => t
  | _m+1, dates, _ => endDate (dates ∘ Fin.succ) (dates 0)

private theorem endDate_last {m : ℕ} (dates : Fin (m+1) → ℝ) (t : ℝ) :
    endDate dates t = dates (Fin.last m) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => rw [endDate, ih, Function.comp_apply, Fin.succ_last]

private theorem waitPull_add {c : Constants} (x : Realized c) (a b : ℝ) (B : Op x.H) :
    waitMap x a (waitMap x b B) = waitMap x (a+b) B := by
  simp only [waitMap, ← rotationPull]
  apply operatorDiag
  intro v
  rw [rotationInner, rotationInner, rotationInner,
    show x.wait b (x.wait a v) = x.wait (b+a) v from x.D.S.wait_add b a v, add_comm b a]

private theorem waitPull_zero {c : Constants} (x : Realized c) (B : Op x.H) :
    waitMap x 0 B = B := by
  rw [waitMap, ← rotationPull]
  apply operatorDiag
  intro v
  rw [rotationInner]
  have h : x.wait 0 v = v := by
    rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  rw [h]

private theorem successProjection_sandwich {H : Hilbert} (A : Spectrum H)
    {D : Set ℝ} (hD : MeasurableSet D) (B : Op H) :
    sandwich (A.P D) B = A.P D * B * A.P D := by
  change (A.P D).adjoint * (B * A.P D) = _
  rw [(A.symm D hD).adjoint_eq, mul_assoc]

private theorem successProjection_complement {H : Hilbert} (A : Spectrum H)
    {D : Set ℝ} (hD : MeasurableSet D) : 1 - A.P D = A.P Dᶜ := by
  symm
  apply eq_sub_of_add_eq
  apply operatorDiag
  intro v
  rw [add_apply, inner_add_right, one_apply_eq_self]
  change ⟪v, (fromSpectral A).P Dᶜ v⟫_ℂ + ⟪v, (fromSpectral A).P D v⟫_ℂ = _
  rw [← (fromSpectral A).self hD v, ← (fromSpectral A).self hD.compl v]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_add]
  exact congrArg Complex.ofReal ((add_comm _ _).trans (splitNorm A hD v))

private theorem successPath_norm {c : Constants} (x : Realized c) (A : Spectrum x.H)
    (S : ℝ) (n : ℕ) {m : ℕ} (dates : Fin m → ℝ) (t : ℝ)
    (B : Op x.H) (hB : ‖B‖ ≤ 1) :
    ‖pathPull x A S n dates (fun _ => true) t B‖ ≤ 1 := by
  induction m generalizing t with
  | zero => exact hB
  | succ m ih =>
    let D := confidence S n (dates 0)
    have hP : ‖A.P D‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul]
      exact (fromSpectral A).contract (measurableSet_confidence S n (dates 0)) v
    change ‖waitMap x ((dates 0-t)*c.length)
      (A.P D * pathPull x A S n (dates ∘ Fin.succ) (fun _ => true) (dates 0) B * A.P D)‖ ≤ 1
    rw [waitMap, ← rotationPull]
    have hTail := ih (dates ∘ Fin.succ) (dates 0)
    have hProduct : ‖A.P D * pathPull x A S n (dates ∘ Fin.succ) (fun _ => true) (dates 0) B‖ ≤ 1 := by
      exact (norm_mul_le _ _).trans (by simpa only [one_mul] using
        (mul_le_mul hP hTail (norm_nonneg _) zero_le_one))
    exact (pullNorm _ _).trans ((norm_mul_le _ _).trans (by simpa only [one_mul] using
      (mul_le_mul hProduct hP (norm_nonneg _) zero_le_one)))

private theorem rotation_waitMap {c : Constants} (x : Realized c) (s : ℝ) (B : Op x.H) :
    (rotation (x.wait s)).pull B = waitMap x s B := rotationPull _ _

set_option maxHeartbeats 400000 in
private theorem successPath_read_error {c : Constants} (x : Realized c) {F : Hilbert}
    (A : Spectrum x.H) (S : ℝ) (n : ℕ) {m : ℕ} (dates : Fin m → ℝ) (t : ℝ)
    (U : Channel F x.H) (input : State F) (B : Op x.H) (hB : ‖B‖ ≤ 1) :
    ‖input.read (U.pull (pathPull x A S n dates (fun _ => true) t B)) -
      input.read (U.pull (waitMap x ((endDate dates t-t)*c.length) B))‖ ≤
      2 * ∑ i, Real.sqrt (probability input
        (U.pull (waitMap x ((dates i-t)*c.length) (A.P (confidence S n (dates i))ᶜ)))) := by
  induction m generalizing t U with
  | zero =>
    simp [pathPull, endDate, waitPull_zero]
  | succ m ih =>
    let D := confidence S n (dates 0)
    let tail := dates ∘ Fin.succ
    let V := postChannel U (rotation (x.wait ((dates 0-t)*c.length)))
    let C := pathPull x A S n tail (fun _ => true) (dates 0) B
    have hD : MeasurableSet D := measurableSet_confidence S n (dates 0)
    have hProj : ConfidenceProjection (A.P D) :=
      ⟨A.symm D hD, by rw [IsIdempotentElem, ← A.inter D D hD hD, Set.inter_self]⟩
    obtain ⟨ρ, hρ⟩ := channelState V input
    have hRms := (confidence_projection_read_error (A.P D) hProj ρ C
      (successPath_norm x A S n tail (dates 0) B hB)).1
    rw [← hρ _, ← hρ _, successProjection_complement A hD, probability, ← hρ _] at hRms
    simp only [V, postChannel_pull, rotation_waitMap] at hRms
    have hTail := ih tail (dates 0) V
    simp only [V, postChannel_pull, rotation_waitMap, waitPull_add, tail, Function.comp_apply] at hTail
    rw [show (dates 0 - t)*c.length + (endDate (dates ∘ Fin.succ) (dates 0) - dates 0)*c.length =
      (endDate dates t-t)*c.length by rw [endDate]; ring] at hTail
    have hTailTime (i : Fin m) :
        (dates 0 - t)*c.length + (dates i.succ-dates 0)*c.length = (dates i.succ-t)*c.length := by ring
    simp_rw [hTailTime] at hTail
    rw [Fin.sum_univ_succ, mul_add]
    change ‖input.read (U.pull (waitMap x ((dates 0-t)*c.length) (A.P D * C * A.P D))) -
      input.read (U.pull (waitMap x ((endDate dates t-t)*c.length) B))‖ ≤ _
    rw [← successProjection_sandwich A hD]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (input.read (U.pull (waitMap x ((dates 0-t)*c.length) C))) _).trans
      (add_le_add hRms hTail)

/-- An arbitrary contraction as terminal effect, after the canonical
all-success path ending at the requested clock date. -/
theorem confidence_all_success_read_error {c : Constants} (x : Realized c) {F : Hilbert}
    (A : Spectrum x.H) (S : ℝ) (n : ℕ) {m : ℕ} (dates : Fin (m+1) → ℝ) (t stop : ℝ)
    (hStop : dates (Fin.last m) = stop) (U : Channel F x.H) (input : State F)
    (B : Op x.H) (hB : ‖B‖ ≤ 1) :
    ‖input.read (U.pull (pathPull x A S n dates (fun _ => true) t B)) -
      input.read (U.pull (waitMap x ((stop-t)*c.length) B))‖ ≤
      2 * ∑ i, Real.sqrt (probability input
        (U.pull (waitMap x ((dates i-t)*c.length) (A.P (confidence S n (dates i))ᶜ)))) := by
  have h := successPath_read_error x A S n dates t U input B hB
  rwa [endDate_last, hStop] at h

end QG.Scalar.Measurements.Laboratory
