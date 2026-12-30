import QG.ScalarModel.Laboratory

/-! Volume III · Compare binary confidence tests on the unmonitored path. -/

noncomputable section
open MeasureTheory
open scoped Classical
open QG.ScalarModel

namespace QG.Canonical.Timing

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

def clockBin (n : ℕ) (q : ℝ) : ℤ :=
  ⌊(n : ℝ)^4 * (q / (n : ℝ)^12 - 1 / 2)⌋

def confidence (S : ℝ) (n : ℕ) (a : ℝ) : Set ℝ :=
  {q | |clockBin n q - ⌊(n : ℝ)^4 * (a / S)⌋| ≤ 1}

theorem measurableSet_confidence (S : ℝ) (n : ℕ) (a : ℝ) :
    MeasurableSet (confidence S n a) := by
  have continuousScale : Continuous (fun q : ℝ => (n : ℝ)^4 * (q / (n : ℝ)^12 - 1 / 2)) := by
    fun_prop
  exact (Int.measurable_floor.comp continuousScale.measurable)
    (MeasurableSet.of_discrete : MeasurableSet {k : ℤ | |k - ⌊(n : ℝ)^4 * (a / S)⌋| ≤ 1})

theorem confidenceAmplitude_eq_one_of_adjacent (S : ℝ) (n : ℕ) (a : ℝ) {q₀ q₁ : ℝ}
    (lower : clockBin n q₀ = ⌊(n : ℝ)^4 * (a / S)⌋ - 1 ∨
      clockBin n q₀ = ⌊(n : ℝ)^4 * (a / S)⌋)
    (adjacent : clockBin n q₁ = clockBin n q₀ + 1) :
    (confidence S n a).indicator (fun _ => (1 : ℂ)) q₀ = 1 ∧
    (confidence S n a).indicator (fun _ => (1 : ℂ)) q₁ = 1 := by
  have accepted : q₀ ∈ confidence S n a ∧ q₁ ∈ confidence S n a := by
    simp only [confidence, Set.mem_ofPred_eq, abs_le]
    omega
  exact ⟨Set.indicator_of_mem accepted.1 _, Set.indicator_of_mem accepted.2 _⟩

def pathPull (x : Realized c) (A : Spectrum x.H) (S : ℝ) (n : ℕ) :
    {m : ℕ} → (Fin m → ℝ) → (Fin m → Bool) → ℝ → Pull x.H x.H
  | 0, _, _, _ => id
  | _m + 1, dates, outcomes, previous =>
      let D := confidence S n (dates 0)
      let P := A.P (if outcomes 0 then D else Dᶜ)
      waitMap x ((dates 0 - previous) * c.length) ∘
        (fun B => P * B * P) ∘
        pathPull x A S n (dates ∘ Fin.succ) (outcomes ∘ Fin.succ) (dates 0)

def stampEvent (width : ℝ) (dates : List ℝ) : Set (ℕ × (ℕ → ℝ)) :=
  {r | r.1 = dates.length ∧ ∀ i : Fin dates.length, |r.2 i.val - dates.get i| ≤ width}

theorem measurableSet_stampEvent (width : ℝ) (dates : List ℝ) :
    MeasurableSet (stampEvent width dates) := by
  have event_eq : stampEvent width dates =
      {r : ℕ × (ℕ → ℝ) | r.1 = dates.length} ∩
        ⋂ i : Fin dates.length, {r | |r.2 i.val - dates.get i| ≤ width} := by
    ext r
    simp [stampEvent]
  rw [event_eq]
  refine (measurable_fst (measurableSet_singleton dates.length)).inter
    (MeasurableSet.iInter fun i => ?_)
  exact measurableSet_le (((measurable_pi_apply i.val).comp measurable_snd).sub
    measurable_const).abs measurable_const

theorem stampEvent_count {width : ℝ} {dates : List ℝ} {r : ℕ × (ℕ → ℝ)}
    (h : r ∈ stampEvent width dates) : r.1 = dates.length :=
  h.1

def branch {m : ℕ} (T : Lab.Installation w ι) (s : Lab.Program) (S : ℝ) (n : ℕ) (t : ℝ)
    (dates : Fin m → ℝ) (outcomes : Fin m → Bool) : Pull (Register Lab.Letter) x.H :=
  (T.openAt s t).localOutput 0 ∘
    pathPull x (w.Φ (T.modes.q (T.pilot s 7))) S n dates outcomes t

def Confidence (T : Lab.Installation w ι) (s : Lab.Program) (S : ℝ) (n : ℕ) (δ t : ℝ)
    {m : ℕ} (dates : Fin m → ℝ) (stamps : List ℝ) : Prop :=
  let A := w.Φ (T.modes.q (T.pilot s 7))
  let o := T.openAt s t
  let U := Lab.terminal s S n .second
  (∀ input ∈ Lab.allowed,
    (∑ i : Fin m, Real.sqrt
      (probability input (o.localOutput (dates i - t) (A.P (confidence S n (dates i))ᶜ)))) ≤ δ) ∧
  (∃ total : Channel (Register Lab.Letter) x.H,
    (∀ B, (∑ outcomes : Fin m → Bool, branch T s S n t dates outcomes B) = total.pull B) ∧
    ErrorLE total.pull (o.localOutput (U - t)) δ Lab.allowed) ∧
  ∀ input ∈ Lab.allowed,
    let D := stampEvent (δ * Lab.window S n) stamps
    1 - δ ≤ probability input
      (branch T s S n t dates (fun _ => true) (((T.triggers s).event 0 D).pull 1))

section ProjectionSequence
open scoped InnerProductSpace

variable {H : Hilbert}

/-- A success projection, whose complementary stop projection is `1 - D`. -/
def ConfidenceProjection (D : Op H) : Prop :=
  IsSelfAdjoint D ∧ IsIdempotentElem D

theorem confidenceProjection_split (D : Op H) (hD : ConfidenceProjection D) (v : H.E) :
    ‖D v‖ ^ 2 + ‖(1 - D) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have idem : D (D v) = D v := congrArg (fun T : Op H => T v) hD.2.eq
  have stop : D ((1 - D) v) = 0 := by
    rw [sub_apply, one_apply_eq_self, map_sub, idem, sub_self]
  have orth : ⟪D v, (1 - D) v⟫_ℂ = 0 := calc
    _ = ⟪v, D.adjoint ((1 - D) v)⟫_ℂ := (D.adjoint_inner_right _ _).symm
    _ = 0 := by rw [hD.1.adjoint_eq, stop, inner_zero_right]
  have split : D v + (1 - D) v = v := by
    simp only [sub_apply, one_apply_eq_self]
    abel
  have normSplit := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [split] at normSplit
  simpa only [pow_two] using normSplit.symm

/-- The entries in chronological order are the first-failure operators,
followed by the all-success operator. An empty sequence has just the identity. -/
def outcomeOperator : (ds : List (Op H)) → Fin (ds.length + 1) → Op H
  | [] => fun _ => 1
  | D :: ds => Fin.cons (1 - D) (fun i => outcomeOperator ds i * D)

def successColumn (ds : List (Op H)) (v : H.E) : H.E :=
  outcomeOperator ds (Fin.last ds.length) v

def firstFailureColumns (ds : List (Op H)) (v : H.E) : List H.E :=
  List.ofFn fun i : Fin ds.length => outcomeOperator ds i.castSucc v

def untestedFailureNormSum (ds : List (Op H)) (v : H.E) : ℝ :=
  (ds.map fun D => ‖(1 - D) v‖).sum

theorem successColumn_cons (D : Op H) (ds : List (Op H)) (v : H.E) :
    successColumn (D :: ds) v = successColumn ds (D v) := by
  change outcomeOperator (D :: ds) (Fin.last (ds.length + 1)) v = _
  rw [← Fin.succ_last, outcomeOperator, Fin.cons_succ]
  rfl

private theorem sum_outcomeOperator_sq (ds : List (Op H))
    (hds : ∀ D ∈ ds, ConfidenceProjection D) (v : H.E) :
    (∑ i, ‖outcomeOperator ds i v‖ ^ 2) = ‖v‖ ^ 2 := by
  induction ds generalizing v with
  | nil => simp [outcomeOperator]
  | cons D ds ih =>
    have hD := hds D List.mem_cons_self
    have tail (E : Op H) (hE : E ∈ ds) := hds E (List.mem_cons_of_mem _ hE)
    rw [Fin.sum_univ_succ]
    simp only [outcomeOperator, Fin.cons_zero, Fin.cons_succ, mul_apply_eq_comp]
    change ‖(1 - D) v‖ ^ 2 + (∑ i : Fin (ds.length + 1), ‖outcomeOperator ds i (D v)‖ ^ 2) = _
    rw [ih tail (D v), add_comm]
    exact confidenceProjection_split D hD v

theorem success_sq_add_firstFailure_sq (ds : List (Op H))
    (hds : ∀ D ∈ ds, ConfidenceProjection D) (v : H.E) :
    ‖successColumn ds v‖ ^ 2 + ((firstFailureColumns ds v).map fun u => ‖u‖ ^ 2).sum =
      ‖v‖ ^ 2 := by
  have split := sum_outcomeOperator_sq ds hds v
  rw [Fin.sum_univ_castSucc] at split
  simpa only [successColumn, firstFailureColumns, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, add_comm] using split

theorem successColumn_norm_le (ds : List (Op H)) (hds : ∀ D ∈ ds, ConfidenceProjection D)
    (v : H.E) : ‖successColumn ds v‖ ≤ ‖v‖ := by
  have failures : 0 ≤ ((firstFailureColumns ds v).map fun u => ‖u‖ ^ 2).sum := by
    rw [firstFailureColumns, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [success_sq_add_firstFailure_sq ds hds v]

private theorem successColumn_norm_sub (D : Op H) (v : H.E) :
    ‖D v - v‖ = ‖(1 - D) v‖ := by
  rw [sub_apply, one_apply_eq_self, norm_sub_rev]

theorem success_sub_le_untestedFailureNormSum (ds : List (Op H))
    (hds : ∀ D ∈ ds, ConfidenceProjection D) (v : H.E) :
    ‖successColumn ds v - v‖ ≤ untestedFailureNormSum ds v := by
  induction ds with
  | nil => simp [successColumn, outcomeOperator, untestedFailureNormSum]
  | cons D ds ih =>
    have tail (E : Op H) (hE : E ∈ ds) := hds E (List.mem_cons_of_mem _ hE)
    rw [successColumn_cons]
    have split : successColumn ds (D v) - v =
        successColumn ds (D v - v) + (successColumn ds v - v) := by
      unfold successColumn
      rw [map_sub, sub_add_sub_cancel]
    calc
      _ ≤ ‖successColumn ds (D v - v)‖ + ‖successColumn ds v - v‖ := by
        rw [split]
        exact norm_add_le _ _
      _ ≤ ‖D v - v‖ + untestedFailureNormSum ds v :=
        add_le_add (successColumn_norm_le ds tail _) (ih tail)
      _ = _ := by rw [successColumn_norm_sub]; rfl

private def packedColumns (ds : List (Op H)) (v : H.E) :
    PiLp 2 (fun _ : Fin (ds.length + 1) => H.E) :=
  WithLp.toLp 2 (fun i => outcomeOperator ds i v)

private def packedUntested (ds : List (Op H)) (v : H.E) :
    PiLp 2 (fun _ : Fin (ds.length + 1) => H.E) :=
  WithLp.toLp 2 (fun i => if i = Fin.last ds.length then v else 0)

private def packedError (ds : List (Op H)) (v : H.E) :
    PiLp 2 (fun _ : Fin (ds.length + 1) => H.E) :=
  packedColumns ds v - packedUntested ds v

private theorem packedError_norm_sq (ds : List (Op H)) (v : H.E) :
    ‖packedError ds v‖ ^ 2 =
      ‖successColumn ds v - v‖ ^ 2 + ((firstFailureColumns ds v).map fun u => ‖u‖ ^ 2).sum := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
  simp only [packedError, packedColumns, packedUntested, PiLp.sub_apply,
    Fin.castSucc_ne_last, ite_false, ite_true, sub_zero, successColumn, firstFailureColumns,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, add_comm]

private theorem packedError_cons_norm (D : Op H) (ds : List (Op H)) (v : H.E) :
    ‖packedError (D :: ds) v‖ =
      ‖WithLp.toLp 2 ((1 - D) v, packedColumns ds (D v) - packedUntested ds v)‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have first_ne_last : (0 : Fin (ds.length + 2)) ≠ (Fin.last ds.length).succ :=
    (Fin.succ_ne_zero _).symm
  simp only [packedError, packedColumns, packedUntested, PiLp.sub_apply,
    outcomeOperator, Fin.cons_zero, Fin.cons_succ, mul_apply_eq_comp, List.length_cons,
    first_ne_last, ite_false, sub_zero, ← Fin.succ_last, Fin.succ_inj]

/-- Compare the full stopped experiment to the input in the success slot
with zero in the failure slots. Each step costs at most √2 times the loss
of that projection on the same untested input. -/
private theorem packedError_norm_le (ds : List (Op H)) (hds : ∀ D ∈ ds, ConfidenceProjection D)
    (v : H.E) : ‖packedError ds v‖ ≤ Real.sqrt 2 * untestedFailureNormSum ds v := by
  induction ds with
  | nil =>
    apply (sq_le_sq₀ (norm_nonneg _) (by simp [untestedFailureNormSum])).mp
    rw [packedError_norm_sq]
    simp [successColumn, outcomeOperator, firstFailureColumns, untestedFailureNormSum]
  | cons D ds ih =>
    have tail (E : Op H) (hE : E ∈ ds) := hds E (List.mem_cons_of_mem _ hE)
    let step := WithLp.toLp 2 ((1 - D) v, packedColumns ds (D v - v))
    let rest := WithLp.toLp 2 ((0 : H.E), packedError ds v)
    have split : WithLp.toLp 2 ((1 - D) v, packedColumns ds (D v) - packedUntested ds v) =
        step + rest := by
      dsimp only [step, rest]
      rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
      congr 2
      apply PiLp.ext
      intro i
      simp only [packedColumns, packedError, PiLp.sub_apply, PiLp.add_apply, map_sub]
      abel
    have step_norm : ‖step‖ = Real.sqrt 2 * ‖(1 - D) v‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
      dsimp only [step]
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [packedColumns, PiLp.norm_sq_eq_of_L2]
      change ‖(1 - D) v‖ ^ 2 +
        (∑ i : Fin (ds.length + 1), ‖outcomeOperator ds i (D v - v)‖ ^ 2) = _
      rw [sum_outcomeOperator_sq ds tail, successColumn_norm_sub]
      ring
    have rest_norm : ‖rest‖ = ‖packedError ds v‖ := WithLp.norm_toLp_snd 2 H.E _ _
    calc
      _ = ‖step + rest‖ := by rw [packedError_cons_norm, split]
      _ ≤ ‖step‖ + ‖rest‖ := norm_add_le _ _
      _ ≤ Real.sqrt 2 * ‖(1 - D) v‖ + Real.sqrt 2 * untestedFailureNormSum ds v := by
        rw [step_norm, rest_norm]
        exact add_le_add le_rfl (ih tail)
      _ = _ := by simp [untestedFailureNormSum, mul_add]

theorem success_sub_sq_add_firstFailure_sq_le (ds : List (Op H))
    (hds : ∀ D ∈ ds, ConfidenceProjection D) (v : H.E) :
    ‖successColumn ds v - v‖ ^ 2 + ((firstFailureColumns ds v).map fun u => ‖u‖ ^ 2).sum ≤
      2 * (untestedFailureNormSum ds v) ^ 2 := by
  have bound := packedError_norm_le ds hds v
  have nonneg := (norm_nonneg _).trans bound
  have squared := (sq_le_sq₀ (norm_nonneg _) nonneg).mpr bound
  rw [packedError_norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at squared
  exact squared

end ProjectionSequence
end QG.Canonical.Timing
