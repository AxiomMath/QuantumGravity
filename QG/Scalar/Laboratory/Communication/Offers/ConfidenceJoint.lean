import QG.Scalar.Laboratory.Communication.Offers.ConfidencePath
import QG.Scalar.Laboratory.Communication.Offers.ConfidenceComplete
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Apply the confidence checks and intervening signed waits to the
actual field and flag joint output. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition Witness QG.Scalar.Records MeasureTheory
open scoped InnerProductSpace Classical

open private labFlagWait_sandwich labWait_sandwich_eq from QG.Scalar.Laboratory.Controls.LabDatedFlagComparison
open private clockPathChannel clockPathChannel_pull confidenceChannel confidenceChannel_pull from QG.Scalar.Laboratory.Communication.Offers.ConfidencePath

private theorem splitLeft_product {H R K : Hilbert} (J : Split H R K) (B C : Op H) :
    J.left.pull (B * C) = J.left.pull B * J.left.pull C := by
  apply onTotal (pairTotal J)
  rintro ⟨x, y⟩
  rw [mul_apply_eq_comp, J.first, J.first, J.first, mul_apply_eq_comp]

private theorem projection_complement {H : Hilbert} (A : Spectrum H)
    {D : Set ℝ} (hD : MeasurableSet D) : A.P Dᶜ = 1 - A.P D := by
  apply eq_sub_of_add_eq
  apply operatorDiag
  intro v
  rw [add_apply, inner_add_right, one_apply_eq_self]
  change ⟪v, (fromSpectral A).P Dᶜ v⟫_ℂ + ⟪v, (fromSpectral A).P D v⟫_ℂ = _
  rw [← (fromSpectral A).self hD v, ← (fromSpectral A).self hD.compl v]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_add]
  exact congrArg Complex.ofReal ((add_comm _ _).trans (splitNorm A hD v))

private theorem jointClockProjection {H R K : Hilbert} (J : Split H R K) (A : Spectrum H)
    {D : Set ℝ} (hD : MeasurableSet D) :
    ConfidenceProjection (J.left.pull (A.P D)) := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_, ?_⟩
  · rw [← pullAdjoint J.left.toOperation, (A.symm D hD).adjoint_eq]
  · rw [IsIdempotentElem, ← splitLeft_product, ← A.inter D D hD hD, Set.inter_self]

private theorem jointClockProjection_compl {H R K : Hilbert} (J : Split H R K) (A : Spectrum H)
    {D : Set ℝ} (hD : MeasurableSet D) :
    1 - J.left.pull (A.P D) = J.left.pull (A.P Dᶜ) := by
  rw [projection_complement A hD, map_sub, J.left.total]

private theorem jointClockProjection_pull {H R K : Hilbert} (J : Split H R K) (A : Spectrum H)
    {D : Set ℝ} (hD : MeasurableSet D) (B : Op H) (F : Op R) :
    (confidenceProjectionChannel (J.left.pull (A.P D)) (jointClockProjection J A hD)).pull
      (J.left.pull B * J.right.pull F) =
      J.left.pull ((confidenceChannel A hD).pull B) * J.right.pull F := by
  rw [confidenceChannel_pull A hD, map_add, add_mul]
  have hTerm {E : Set ℝ} (hE : MeasurableSet E) :
      sandwich (J.left.pull (A.P E)) (J.left.pull B * J.right.pull F) =
        J.left.pull (A.P E * B * A.P E) * J.right.pull F := by
    change (J.left.pull (A.P E)).adjoint * ((J.left.pull B * J.right.pull F) *
      J.left.pull (A.P E)) = _
    rw [← pullAdjoint J.left.toOperation, (A.symm E hE).adjoint_eq,
      mul_assoc (J.left.pull B), ← (split_commute J (A.P E) F).eq]
    simp only [splitLeft_product, mul_assoc]
  change sandwich (J.left.pull (A.P D)) _ + sandwich (1 - J.left.pull (A.P D)) _ = _
  rw [jointClockProjection_compl J A hD, hTerm hD, hTerm hD.compl]

private def jointClockWaitIso {c : Constants} (x : Realized c) {R K : Hilbert}
    (J : Split x.H R K) (s : ℝ) : Iso K K :=
  Classical.choose (QG.Scalar.Laboratory.labFlagWait_exists J (x.wait s))

private theorem jointClockWaitIso_pair {c : Constants} (x : Realized c) {R K : Hilbert}
    (J : Split x.H R K) (s : ℝ) (u : x.H.E) (f : R.E) :
    jointClockWaitIso x J s (J.pair u f) = J.pair (x.wait s u) f :=
  Classical.choose_spec (QG.Scalar.Laboratory.labFlagWait_exists J (x.wait s)) u f

private def jointClockWait {c : Constants} (x : Realized c) {R K : Hilbert}
    (J : Split x.H R K) (s : ℝ) : Channel K K :=
  inclusionChannel (jointClockWaitIso x J s)

private theorem jointClockWait_pull {c : Constants} (x : Realized c) {R K : Hilbert}
    (J : Split x.H R K) (s : ℝ) (B : Op x.H) (F : Op R) :
    (jointClockWait x J s).pull (J.left.pull B * J.right.pull F) =
      J.left.pull (waitMap x s B) * J.right.pull F := by
  simp only [jointClockWait, inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  rw [labFlagWait_sandwich J _ _ (jointClockWaitIso_pair x J s), labWait_sandwich_eq]

private theorem jointClockWait_comp {c : Constants} (x : Realized c) {R K : Hilbert}
    (J : Split x.H R K) (a b : ℝ) (B : Op K) :
    (jointClockWait x J a).pull ((jointClockWait x J b).pull B) =
      (jointClockWait x J (a + b)).pull B := by
  let U := (jointClockWaitIso x J a).toContinuousLinearMap
  let V := (jointClockWaitIso x J b).toContinuousLinearMap
  let W := (jointClockWaitIso x J (a + b)).toContinuousLinearMap
  have hUV : V.comp U = W := by
    apply onTotal (pairTotal J)
    rintro ⟨u, f⟩
    change jointClockWaitIso x J b (jointClockWaitIso x J a (J.pair u f)) =
      jointClockWaitIso x J (a+b) (J.pair u f)
    rw [jointClockWaitIso_pair, jointClockWaitIso_pair, jointClockWaitIso_pair,
      show x.wait b (x.wait a u) = x.wait (b+a) u from x.D.S.wait_add b a u, add_comm b a]
  simp only [jointClockWait, inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  change sandwich U (sandwich V B) = sandwich W B
  rw [← hUV]
  apply operatorDiag
  intro v
  rw [sandwichEntry, sandwichEntry, sandwichEntry]
  rfl

private def jointPathChannel {c : Constants} (x : Realized c) {R K : Hilbert}
    (J : Split x.H R K) (A : Spectrum x.H) (S : ℝ) (n : ℕ) :
    {m : ℕ} → (Fin m → ℝ) → ℝ → Channel K K
  | 0, _, _ => jointClockWait x J 0
  | _m+1, dates, t =>
      let hD := measurableSet_confidence S n (dates 0)
      let P := J.left.pull (A.P (confidence S n (dates 0)))
      postChannel (jointClockWait x J ((dates 0 - t) * c.length))
        (postChannel (confidenceProjectionChannel P (jointClockProjection J A hD))
          (jointPathChannel x J A S n (dates ∘ Fin.succ) (dates 0)))

private theorem wait_zero_apply {c : Constants} (x : Realized c) (v : x.H.E) : x.wait 0 v = v := by
  rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]

private theorem waitMap_zero {c : Constants} (x : Realized c) (B : Op x.H) : waitMap x 0 B = B := by
  rw [← labWait_sandwich_eq]
  have hId : (x.wait 0).toLinearIsometry.toContinuousLinearMap = (1 : Op x.H) :=
    ContinuousLinearMap.ext (wait_zero_apply x)
  rw [hId]
  apply operatorDiag
  intro v
  rw [sandwichEntry, one_apply_eq_self]

private theorem jointPathChannel_pull {c : Constants} (x : Realized c) {R K : Hilbert}
    (J : Split x.H R K) (A : Spectrum x.H) (S : ℝ) (n : ℕ)
    {m : ℕ} (dates : Fin m → ℝ) (t : ℝ) (B : Op x.H) (F : Op R) :
    (jointPathChannel x J A S n dates t).pull (J.left.pull B * J.right.pull F) =
      J.left.pull ((clockPathChannel x A S n dates t).pull B) * J.right.pull F := by
  induction m generalizing t with
  | zero =>
    rw [jointPathChannel, jointClockWait_pull, waitMap_zero, clockPathChannel, rotationPull, pullOp]
    have hId : unitaryOp (LinearIsometryEquiv.refl ℂ x.H.E) = 1 := rfl
    rw [show (LinearIsometryEquiv.refl ℂ x.H.E).symm =
      LinearIsometryEquiv.refl ℂ x.H.E by rfl, hId, one_mul, mul_one]
  | succ m ih =>
    rw [jointPathChannel, postChannel_pull, postChannel_pull, ih, jointClockProjection_pull,
      jointClockWait_pull, clockPathChannel, postChannel_pull, postChannel_pull, rotationPull]
    rfl

private def finalClockDate : {m : ℕ} → (Fin m → ℝ) → ℝ → ℝ
  | 0, _, t => t
  | _m+1, dates, _ => finalClockDate (dates ∘ Fin.succ) (dates 0)

private theorem finalClockDate_last {m : ℕ} (dates : Fin (m+1) → ℝ) (t : ℝ) :
    finalClockDate dates t = dates (Fin.last m) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => rw [finalClockDate, ih, Function.comp_apply, Fin.succ_last]

private theorem jointClockWait_failure {c : Constants} (x : Realized c) {R K : Hilbert}
    (J : Split x.H R K) (A : Spectrum x.H) (S : ℝ) (n : ℕ) (t a : ℝ) :
    (jointClockWait x J ((a-t)*c.length)).pull
      (1 - J.left.pull (A.P (confidence S n a))) =
      J.left.pull (waitMap x ((a-t)*c.length) (A.P (confidence S n a)ᶜ)) := by
  rw [jointClockProjection_compl J A (measurableSet_confidence S n a)]
  have h := jointClockWait_pull x J ((a-t)*c.length) (A.P (confidence S n a)ᶜ) (1 : Op R)
  simpa only [J.right.total, mul_one] using h

set_option maxHeartbeats 500000 in
private theorem jointPath_completeError_singleton {c : Constants} (x : Realized c) {F R K : Hilbert}
    (J : Split x.H R K) (A : Spectrum x.H) (S : ℝ) (n : ℕ)
    {m : ℕ} (dates : Fin m → ℝ) (t : ℝ) (U : Channel F K) (input : State F) :
    completeError (postChannel U (jointPathChannel x J A S n dates t))
      (postChannel U (jointClockWait x J ((finalClockDate dates t - t)*c.length))) {input} ≤
      2 * ∑ i, Real.sqrt (probability input
        (U.pull (J.left.pull (waitMap x ((dates i-t)*c.length) (A.P (confidence S n (dates i))ᶜ))))) := by
  induction m generalizing t U with
  | zero =>
    simp only [jointPathChannel, finalClockDate, sub_self, zero_mul, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero]
    apply Real.sSup_le _ le_rfl
    rintro _ ⟨I, hI, ρ, _, _, _, σ, τ, hσ, hτ, rfl⟩
    let : Countable I := hI
    have hSame := sameReadings.mp (fun i j B => (hσ i j B).trans (hτ i j B).symm)
    apply csSup_le (Set.nonempty_of_mem (zeroReading σ τ))
    rintro _ ⟨B, _, _, rfl⟩
    rw [hSame B, sub_self, norm_zero]
  | succ m ih =>
    let U' := postChannel U (jointClockWait x J ((dates 0-t)*c.length))
    let P := J.left.pull (A.P (confidence S n (dates 0)))
    let C := confidenceProjectionChannel P
      (jointClockProjection J A (measurableSet_confidence S n (dates 0)))
    let tail := dates ∘ Fin.succ
    let T := jointPathChannel x J A S n tail (dates 0)
    let W := jointClockWait x J ((finalClockDate tail (dates 0) - dates 0)*c.length)
    have hActual : postChannel U (jointPathChannel x J A S n dates t) =
        postChannel (postChannel U' C) T :=
      channel_eq_of_pull_eq fun _ => rfl
    have hIdeal : postChannel U (jointClockWait x J ((finalClockDate dates t-t)*c.length)) =
        postChannel U' W := by
      apply channel_eq_of_pull_eq
      intro B
      simp only [U', W, postChannel_pull, jointClockWait_comp, finalClockDate, tail]
      rw [show (dates 0-t)*c.length +
        (finalClockDate (dates ∘ Fin.succ) (dates 0) - dates 0)*c.length =
        (finalClockDate (dates ∘ Fin.succ) (dates 0)-t)*c.length by ring]
    have hFirst : completeError (postChannel U' C) U' {input} ≤
        2 * Real.sqrt (probability input
          (U.pull (J.left.pull (waitMap x ((dates 0-t)*c.length) (A.P (confidence S n (dates 0))ᶜ))))) := by
      apply confidence_projection_completeError U' P _ {input} (Real.sqrt_nonneg _)
      intro v hv
      have : v = input := hv
      subst v
      simp only [U', postChannel_pull, P, jointClockWait_failure]
      exact le_rfl
    have hTail := ih tail (dates 0) U'
    change completeError (postChannel U' T) (postChannel U' W) {input} ≤ _ at hTail
    have hProb (i : Fin m) :
        U'.pull (J.left.pull (waitMap x ((tail i-dates 0)*c.length)
          (A.P (confidence S n (tail i))ᶜ))) =
        U.pull (J.left.pull (waitMap x ((dates i.succ-t)*c.length)
          (A.P (confidence S n (dates i.succ))ᶜ))) := by
      have h := jointClockWait_pull x J ((tail i-dates 0)*c.length) (A.P (confidence S n (tail i))ᶜ)
        (1 : Op R)
      simp only [J.right.total, mul_one] at h
      rw [← h]
      simp only [U', postChannel_pull, jointClockWait_comp, tail, Function.comp_apply]
      rw [show (dates 0-t)*c.length + (dates i.succ-dates 0)*c.length =
        (dates i.succ-t)*c.length by ring]
      have h' := jointClockWait_pull x J ((dates i.succ-t)*c.length)
        (A.P (confidence S n (dates i.succ))ᶜ) (1 : Op R)
      simpa only [J.right.total, mul_one] using congrArg (fun Z => U.pull Z) h'
    simp_rw [hProb] at hTail
    rw [hActual, hIdeal, Fin.sum_univ_succ, mul_add]
    exact (completeError_triangle (postChannel (postChannel U' C) T)
      (postChannel U' T) (postChannel U' W) _).trans
      (add_le_add ((completeError_post _ _ T _).trans hFirst) hTail)

/-- The actual chronological confidence experiment admits a complete
comparison on the same field and flag space. The budget uses only the
untested clock at each date and holds with every idle untouched. -/
theorem trial_path_complete {c : Constants} {x : Realized c} {R K : Hilbert}
    {β : Type} [Fintype β] (U : Supply β x.H K) (J : Split x.H R K)
    (A : Spectrum x.H) (S : ℝ) (n : ℕ) (t stop : ℝ)
    {m : ℕ} (dates : Fin (m+1) → ℝ) (hStop : dates (Fin.last m) = stop)
    (inputs : Set (State (Register β))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hBudget : ∀ input ∈ inputs,
      2 * ∑ i, Real.sqrt (probability input (U.output.pull
        (J.left.pull (waitMap x ((dates i-t)*c.length) (A.P (confidence S n (dates i))ᶜ))))) ≤ δ) :
    ∃ (actual : Pull (Register β) K) (total : Channel (Register β) K),
      FullFlags U J J (waitMap x ((stop-t)*c.length)) actual ∧
      (∀ B F, total.pull (J.left.pull B * J.right.pull F) =
        ∑ outcomes : Fin (m+1) → Bool,
          U.output.pull (J.left.pull (pathPull x A S n dates outcomes t B) * J.right.pull F)) ∧
      ErrorLE total.pull actual δ inputs := by
  let actual := postChannel U.output (jointClockWait x J ((stop-t)*c.length))
  let total := postChannel U.output (jointPathChannel x J A S n dates t)
  refine ⟨actual.pull, total, ⟨⟨rotation (x.wait ((stop-t)*c.length)),
    fun B => (rotationPull _ B).symm⟩, ⟨actual, fun _ => rfl⟩, ?_⟩, ?_,
    ⟨total, actual, fun _ => ⟨rfl, rfl⟩, ?_⟩⟩
  · intro B F
    rw [postChannel_pull, jointClockWait_pull]
  · intro B F
    rw [postChannel_pull, jointPathChannel_pull, clockPathChannel_pull, map_sum,
      Finset.sum_mul, map_sum]
  · apply Real.sSup_le _ hδ
    rintro _ ⟨I, hI, ρ, input, hInput, hMarginal, σ, τ, hσ, hτ, rfl⟩
    let : Countable I := hI
    have h := jointPath_completeError_singleton x J A S n dates t U.output input
    rw [finalClockDate_last, hStop] at h
    exact (le_completeError (S := {input}) (Set.mem_singleton input) hMarginal hσ hτ).trans
      (h.trans (hBudget input hInput))

end QG.Scalar.Measurements.Laboratory
