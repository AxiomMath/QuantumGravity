import QG.Scalar.Laboratory.Communication.Offers.ConfidenceJoint
import QG.Scalar.Laboratory.Communication.Offers.ConfidenceSelective

/-! Assemble the concrete main and trial confidence predicates from
the untested pilot probability budgets and the exact mesh endpoint. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition Witness QG.Scalar.Records MeasureTheory
open scoped Classical InnerProductSpace

open private waitPull_zero from QG.Scalar.Laboratory.Communication.Offers.ConfidenceSelective

private theorem projection_norm {H : Hilbert} {X : Type} [MeasurableSpace X]
    (A : Spectral H X) {D : Set X} (hD : MeasurableSet D) : ‖A.P D‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact (fromSpectral A).contract hD v

private theorem probability_ge_of_read_error {H : Hilbert} (ρ : State H)
    (A B : Op H) {ε : ℝ} (h : ‖ρ.read A - ρ.read B‖ ≤ ε) :
    probability ρ B - ε ≤ probability ρ A := by
  have hRe := (Complex.abs_re_le_norm (ρ.read A - ρ.read B)).trans h
  simp only [Complex.sub_re] at hRe
  unfold probability
  linarith [(abs_le.mp hRe).1]

variable {c : Constants} {x : Realized c} {w : Field x} {ι β : Type}
  {A : OscFrame w ι} [Fintype β] {press : β → (ι → ℕ) → ι → ℕ}

theorem trialConfidence_of_budget (z : Check) (W : Wiring ι) (side : Rails ι)
    (P : TrialGrid A) (direct : Bool) (o : Fresh A press) (inputs : Set (State (Register β)))
    {S t δ : ℝ} {n : ℕ} {m : ℕ} (dates : Fin (m+1) → ℝ)
    (hS : 0 < S) (hn : 4 ≤ n) (hLocal : z.local) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hRes : S * resolution n 7 ≤ δ * window S n)
    (hStop : dates (Fin.last m) = z.whenRead S n .second)
    (hBudget : ∀ input ∈ inputs, ∑ i, Real.sqrt (probability input
      (o.output (dates i-t) ((w.Φ (A.q ((P.entrance direct).entry 7))).P
        (confidence S n (dates i))ᶜ))) ≤ δ/4)
    (hEnd : ∀ input ∈ inputs, ∃ ρ,
      Reduced (o.output (z.whenRead S n .second-t)) input ρ ∧
      1 - δ/2 ≤ probability ρ (P.endDials.joint.P
        {y | passes n y (targetRow S P.endTag (fun _ => 1) (z.whenRead S n .second)) 1})) :
    trialConfidence P direct ((z.steps W side S n).map Prod.snd) o inputs S n δ t
      (z.whenRead S n .second) dates := by
  let clock := w.Φ (A.q ((P.entrance direct).entry 7))
  let stop := z.whenRead S n .second
  let slots := (z.steps W side S n).map Prod.snd
  let event := stampEvent (δ * window S n) ((slots.filter fun b => decide (b.1 ≤ stop)).map Prod.fst)
  let stamp := trialStamp S n P.endTag stop slots
  let field := postChannel o.supply.output o.split.left
  have hField (a : ℝ) (B : Op x.H) :
      field.pull (waitMap x ((a-t)*c.length) B) = o.output (a-t) B := by
    simp only [field, postChannel_pull, Fresh.output, Function.comp_apply, mul_comm c.length]
  have hm : Measurable stamp := trialStamp_measurable _ _ _ _ _
  let B := P.endDials.joint.P (stamp ⁻¹' event)
  have hB : ‖B‖ ≤ 1 := projection_norm P.endDials.joint ((measurableSet_stampEvent _ _).preimage hm)
  refine ⟨hm, fun input hInput => (hBudget input hInput).trans (by linarith), ?_, ?_⟩
  · apply trial_path_complete o.supply o.split clock S n t stop dates hStop inputs hδ
    intro input hInput
    change 2 * ∑ i, Real.sqrt (probability input
      (field.pull (waitMap x ((dates i-t)*c.length) (clock.P (confidence S n (dates i))ᶜ)))) ≤ δ
    simp_rw [hField]
    linarith [hBudget input hInput]
  · intro input hInput
    obtain ⟨ρ, hρ, hEnd⟩ := hEnd input hInput
    have hStamp := trialStamp_output_probability z W side P o input ρ hS hn hLocal hδ₁ hRes hρ hEnd
    have hStamp' : 1 - δ/2 ≤ probability input (o.output (stop-t) B) := hStamp
    have hPath := confidence_all_success_read_error x clock S n dates t stop hStop field input B hB
    simp_rw [hField] at hPath
    have hPathProb := probability_ge_of_read_error input
      (field.pull (pathPull x clock S n dates (fun _ => true) t B))
      (o.output (stop-t) B) hPath
    change 1 - δ ≤ probability input (o.supply.output.pull
      (o.split.left.pull (pathPull x clock S n dates (fun _ => true) t B) * o.split.right.pull 1))
    rw [o.split.right.total, mul_one]
    change 1 - δ ≤ probability input (field.pull (pathPull x clock S n dates (fun _ => true) t B))
    linarith [hStamp', hPathProb, hBudget input hInput]

variable [Fintype ι]

theorem mainConfidence_of_budget (T : Installation w ι) (s : Program)
    (D : Dials T.modes (T.output s)) {S t δ : ℝ} {n : ℕ} {m : ℕ} (dates : Fin (m+1) → ℝ)
    (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hRes : S * resolution n 7 ≤ δ * window S n)
    (hPrinted : printedTimes D s S n (T.label s+1) (commands s S n) (T.triggers s))
    (hStop : dates (Fin.last m) = terminal s S n .second)
    (hBudget : ∀ input ∈ allowed, ∑ i, Real.sqrt (probability input
      ((T.openAt s t).localOutput (dates i-t) ((w.Φ (T.modes.q (T.pilot s 7))).P
        (confidence S n (dates i))ᶜ))) ≤ δ/4)
    (hEnd : ∀ input ∈ allowed, ∃ ρ,
      Reduced ((T.openAt s t).localOutput (terminal s S n .second-t)) input ρ ∧
      1 - δ/2 ≤ probability ρ (D.joint.P
        {y | passes n y (targetRow S (T.label s+1) (fun _ => 1) (terminal s S n .second)) 1})) :
    Confidence T s S n δ t dates ((due s S n).map Prod.fst) := by
  let clock := w.Φ (T.modes.q (T.pilot s 7))
  let stop := terminal s S n .second
  let o := T.openAt s t
  let field := postChannel o.supply.output o.split.left
  have hField (a : ℝ) (B : Op x.H) :
      field.pull (waitMap x ((a-t)*c.length) B) = o.localOutput (a-t) B := rfl
  have hField0 (B : Op x.H) : o.localOutput 0 B = field.pull B := by
    change field.pull (waitMap x (0*c.length) B) = _
    rw [zero_mul, waitPull_zero]
  let event := stampEvent (δ * window S n) ((due s S n).map Prod.fst)
  let B := ((T.triggers s).event 0 event).pull 1
  have hB : ‖B‖ ≤ 1 := by
    change ‖((T.triggers s).event 0 event).pull 1‖ ≤ 1
    exact (pullNorm _ _).trans ContinuousLinearMap.norm_id_le
  refine ⟨fun input hInput => (hBudget input hInput).trans (by linarith), ?_, ?_⟩
  · have hJointBudget : ∀ input ∈ allowed,
        2 * ∑ i, Real.sqrt (probability input
          (o.supply.output.pull (o.split.left.pull (waitMap x ((dates i-t)*c.length)
            (clock.P (confidence S n (dates i))ᶜ))))) ≤ δ := by
      intro input hInput
      change 2 * ∑ i, Real.sqrt (probability input
        (field.pull (waitMap x ((dates i-t)*c.length) (clock.P (confidence S n (dates i))ᶜ)))) ≤ δ
      simp_rw [hField]
      linarith [hBudget input hInput]
    obtain ⟨actual, total, hActual, hLaw, hError⟩ := trial_path_complete o.supply o.split clock S n
      t stop dates hStop allowed hδ hJointBudget
    have hFieldError := ErrorLE_post o.split.left hError
    refine ⟨postChannel total o.split.left, fun Y => ?_, ?_⟩
    · have hY := hLaw Y (1 : Op (Register Flag))
      simp only [o.split.right.total, mul_one] at hY
      change (∑ outcomes, o.localOutput 0 (pathPull x clock S n dates outcomes t Y)) =
        total.pull (o.split.left.pull Y)
      simp only [hField0]
      exact hY.symm
    · have hEq (Y : Op x.H) : (actual ∘ o.split.left.pull) Y = o.localOutput (stop-t) Y := by
        have hY := hActual.2.2 Y (1 : Op (Register Flag))
        simpa only [o.split.right.total, mul_one, Function.comp_apply, Opening.localOutput] using hY
      obtain ⟨V, Z, he, hb⟩ := hFieldError
      exact ⟨V, Z, fun Y => ⟨(he Y).1, (hEq Y).symm.trans (he Y).2⟩, hb⟩
  · intro input hInput
    obtain ⟨ρ, hρ, hEnd⟩ := hEnd input hInput
    have hStamp := mainStamp_output_probability T s D input ρ hS hn hdiv hδ₁ hRes hPrinted hρ hEnd
    change 1 - δ/2 ≤ probability input (field.pull (waitMap x ((stop-t)*c.length) B)) at hStamp
    have hPath := confidence_all_success_read_error x clock S n dates t stop hStop field input B hB
    simp_rw [hField] at hPath
    have hPathProb := probability_ge_of_read_error input
      (field.pull (pathPull x clock S n dates (fun _ => true) t B))
      (field.pull (waitMap x ((stop-t)*c.length) B)) hPath
    change 1 - δ ≤ probability input (o.localOutput 0 (pathPull x clock S n dates (fun _ => true) t B))
    rw [hField0]
    linarith [hStamp, hPathProb, hBudget input hInput]

end QG.Scalar.Measurements.Laboratory
