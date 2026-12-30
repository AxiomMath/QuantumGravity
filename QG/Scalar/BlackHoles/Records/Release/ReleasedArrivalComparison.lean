import QG.Scalar.BlackHoles.Records.Memory.ArrivalCoefficientComparison
import QG.Canonical.BlackHoles.IncidentCalibration

/-! The canonical release transfer gives the physical comparison on the capped arrival tests. -/

noncomputable section

open MeasureTheory Filter
open scoped Classical ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn
open QG.ScalarModel.Null

namespace QG.Scalar.Records

set_option maxHeartbeats 1000000

private theorem releaseGood_measurable :
    MeasurableSet {a : JointIndex | selected a.1.1 ∧ a.1.2.1 = true ∧
      workingFrequencies a.1.1.1 a.2.1 a.2.2.1} := by
  have hSelected : MeasurableSet {a : JointIndex | selected a.1.1} :=
    (measurableSet_singleton (true, true)).preimage (by fun_prop)
  have hSuccess : MeasurableSet {a : JointIndex | a.1.2.1 = true} :=
    (measurableSet_singleton true).preimage (by fun_prop)
  have hJ : Measurable (fun a : JointIndex => a.1.1.1) := by fun_prop
  have hD : Measurable (fun a : JointIndex => a.2.1) := by fun_prop
  have hEta : Measurable (fun a : JointIndex => a.2.2.1) := by fun_prop
  have hj (f : ℕ → ℝ) : Measurable (fun a : JointIndex => f a.1.1.1) :=
    (measurable_of_countable f).comp hJ
  exact hSelected.inter (hSuccess.inter
    (((measurableSet_lt (hj fun j => r j / 4) hD).inter
      (measurableSet_lt hD (hj fun j => 3 * r j))).inter
      (((measurableSet_lt (hj fun j => r j / 5) hEta).inter
        (measurableSet_lt hEta (hj fun j => 21 * r j / 10))).inter
        (measurableSet_le ((hD.sub hEta).abs) (hj fun j => (r j) ^ (-1/4 : ℝ))))))

private theorem ofReal_norm_sq_L2 {H : Hilbert} {α : Type} [MeasurableSpace α]
    {μ : Measure α} (v : Lp H.E 2 μ) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ a, ENNReal.ofReal (‖v a‖ ^ 2) ∂μ := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable v),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem norm_sq_releaseBudget {H : Hilbert} {α : Type} [MeasurableSpace α]
    {μ : Measure α} {good : Set α} (hGood : MeasurableSet good) {p q : α → H.E}
    (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
    ENNReal.ofReal (‖hp.toLp p - hq.toLp q‖ ^ 2) ≤
      (∫⁻ a in good, ENNReal.ofReal (‖p a - q a‖ ^ 2) ∂μ) +
      2 * (∫⁻ a in goodᶜ, ENNReal.ofReal (‖p a‖ ^ 2) ∂μ) +
      2 * (∫⁻ a in goodᶜ, ENNReal.ofReal (‖q a‖ ^ 2) ∂μ) := by
  rw [ofReal_norm_sq_L2]
  have hEq : (∫⁻ a, ENNReal.ofReal (‖(hp.toLp p - hq.toLp q) a‖ ^ 2) ∂μ) =
      ∫⁻ a, ENNReal.ofReal (‖p a - q a‖ ^ 2) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (hp.toLp p) (hq.toLp q), hp.coeFn_toLp, hq.coeFn_toLp] with a h₁ h₂ h₃
    rw [h₁]
    simp only [Pi.sub_apply, h₂, h₃]
  rw [hEq, ← lintegral_add_compl _ hGood, add_assoc]
  apply add_le_add_right
  have hMeasP : AEMeasurable (fun a => ENNReal.ofReal (‖p a‖ ^ 2)) (μ.restrict goodᶜ) :=
    ((hp.restrict goodᶜ).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ a in goodᶜ, 2 * ENNReal.ofReal (‖p a‖ ^ 2) + 2 * ENNReal.ofReal (‖q a‖ ^ 2) ∂μ := by
      apply lintegral_mono
      intro a
      have h := norm_sub_le (p a) (q a)
      have hsq := (sq_le_sq₀ (norm_nonneg (p a - q a)) (by positivity)).mpr h
      have hs : ‖p a - q a‖ ^ 2 ≤ 2 * ‖p a‖ ^ 2 + 2 * ‖q a‖ ^ 2 := by
        nlinarith only [hsq, sq_nonneg (‖p a‖ - ‖q a‖)]
      apply (ENNReal.ofReal_le_ofReal hs).trans_eq
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ = _ := by
      have hTwo : AEMeasurable (fun a => (2 : ℝ≥0∞) * ENNReal.ofReal (‖p a‖ ^ 2))
          (μ.restrict goodᶜ) := aemeasurable_const.mul hMeasP
      rw [lintegral_add_left' hTwo, lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ (by norm_num)]

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := ↥(joinOnlyPart Q)

/-- The canonical whole-release coefficient target for this occupied
arrival, in the same placement measure. -/
def releasedArrivalTarget (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (m : ℕ) (v : Letters.E)
    (hTransfer : I.released.transfers R hR (loadTime R) (arrival A i R h v) m) :
    Lp x.H.E 2 (((I.released.placement R).labelMeasure.prod volume) : Measure JointIndex) :=
  (Classical.choose_spec hTransfer).1.toLp (Classical.choose hTransfer)

/-- The released coefficient target in the same canonical transfer supplies
the physical arrival comparison, with the original capped test matrix. -/
theorem receiptCappedArrival_of_canonicalRelease (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (m : ℕ) (v : Letters.E)
    (hTransfer : I.released.transfers R hR (loadTime R) (arrival A i R h v) m) :
    let P := I.released.placement R
    let read := QG.Scalar.Binding.coefficientIso P.output
    let target := releasedArrivalTarget I hR m v hTransfer
    ∃ comparison : x.H.E,
      ‖arrival A i R h v - comparison‖ ^ 2 ≤ 3 * (R ^ m)⁻¹ ∧
      ∀ a : JoinOldRemovalIndex V, ∀ j : Modes (Q := Q),
        ⟪receiptCappedRemovedModeTest V U a j, comparison⟫_ℂ =
          ⟪read (f.stopped.symm (receiptCappedRemovedModeTest V U a j)), target⟫_ℂ := by
  intro P read target
  let stopped := f.stopped.symm (arrival A i R h v)
  let good := {a : JointIndex | selected a.1.1 ∧ a.1.2.1 = true ∧
    workingFrequencies a.1.1.1 a.2.1 a.2.2.1}
  let p := P.output.read (P.working stopped)
  let μ := P.labelMeasure.prod (volume : Measure (ℝ × ℝ × Space3))
  let budget : ℝ := (R ^ m)⁻¹
  let fibre := Classical.choose hTransfer
  obtain ⟨hf, _, _, hbudget⟩ := Classical.choose_spec hTransfer
  change (∫⁻ a in good, ENNReal.ofReal (‖p a - fibre a‖ ^ 2) ∂μ) +
    (∫⁻ a in goodᶜ, ENNReal.ofReal (‖p a‖ ^ 2) ∂μ) +
    (∫⁻ a in goodᶜ, ENNReal.ofReal (‖fibre a‖ ^ 2) ∂μ) +
    ENNReal.ofReal (‖stopped - P.working stopped‖ ^ 2) ≤ ENNReal.ofReal budget at hbudget
  let a := ‖read (P.working stopped) - target‖
  let b := ‖stopped - P.working stopped‖
  have hJoint : ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) ≤
      2 * ENNReal.ofReal budget := by
    have hFirst : ENNReal.ofReal (a ^ 2) ≤
        (∫⁻ a in good, ENNReal.ofReal (‖p a - fibre a‖ ^ 2) ∂μ) +
        2 * (∫⁻ a in goodᶜ, ENNReal.ofReal (‖p a‖ ^ 2) ∂μ) +
        2 * (∫⁻ a in goodᶜ, ENNReal.ofReal (‖fibre a‖ ^ 2) ∂μ) :=
      norm_sq_releaseBudget (μ := μ) releaseGood_measurable (P.output.square (P.working stopped)) hf
    refine (add_le_add_left hFirst _).trans ?_
    let g := ∫⁻ a in good, ENNReal.ofReal (‖p a - fibre a‖ ^ 2) ∂μ
    let u := ∫⁻ a in goodᶜ, ENNReal.ofReal (‖p a‖ ^ 2) ∂μ
    let w := ∫⁻ a in goodᶜ, ENNReal.ofReal (‖fibre a‖ ^ 2) ∂μ
    let d := ENNReal.ofReal (b ^ 2)
    change g + 2 * u + 2 * w + 2 * d ≤ 2 * ENNReal.ofReal budget
    calc
      _ ≤ 2 * (g + u + w + d) := by
        rw [mul_add, mul_add, mul_add]
        exact add_le_add (add_le_add (add_le_add
          (le_mul_of_one_le_left (show 0 ≤ g from zero_le) (by norm_num)) le_rfl) le_rfl) le_rfl
      _ ≤ _ := mul_le_mul_right hbudget 2
  have hJoint' : a ^ 2 + 2 * b ^ 2 ≤ 2 * budget := by
    have he (y : ℝ) : ENNReal.ofReal (2 * y) = 2 * ENNReal.ofReal y := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num
    apply (ENNReal.ofReal_le_ofReal_iff (by dsimp [budget]; positivity)).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity), he, he]
    exact hJoint
  obtain ⟨comparison, herr, hcoeff⟩ := receiptCappedArrival_of_releaseCoefficients V U I v target
  have hError : ‖arrival A i R h v - comparison‖ ^ 2 ≤ (a + b) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) herr 2
  have hBudget : (a + b) ^ 2 ≤ 3 * budget := by
    nlinarith only [hJoint', sq_nonneg (a - 2 * b)]
  exact ⟨comparison, hError.trans hBudget, hcoeff⟩

/-- The occupation certificate applies to each unit-ball arrival at the
actual load time, eventually in the original scale. -/
theorem arrival_releasedTransfers_eventually (I : QG.Canonical.BH.Inputs B)
    (hI : I.onOccupation A b) (i : Bool) (m : ℕ) :
    ∀ᶠ R in atTop, ∀ h : R ≥ A.first, ∀ v : Letters.E, ‖v‖ ≤ 1 →
      I.released.transfers R ((zero_lt_one.trans A.floor).trans_le h)
        (loadTime R) (arrival A i R h v) m := by
  have hT := hI.2.2 i m 1 (by norm_num)
  filter_upwards [hT, B.Y.active 1 (by norm_num), eventually_ge_atTop (1 : ℝ)] with R ht ha hLarge
  intro h v hv
  have hstart : QG.Canonical.BH.startTime B R ≤ R ^ (2 : ℕ) := by
    exact (le_abs_self _).trans (by
      simpa only [QG.Canonical.BH.startTime, id_eq, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
        using ha)
  have hload : QG.Canonical.BH.startTime B R ≤ loadTime R :=
    hstart.trans ((pow_le_pow_right₀ hLarge (by decide : (2 : ℕ) ≤ 3)).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hLarge) _) (by norm_num : (1 : ℝ) ≤ 120)))
  exact (ht h (loadTime R) ⟨hload, mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans hLarge) _)⟩ v hv).1

set_option maxHeartbeats 1500000 in
/-- The actual release target gives the capped old-removal array on the
physical arrival with its weighted square error. -/
theorem receiptCappedRemoval_weighted_of_canonicalRelease (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (S : Op (Register (Modes (Q := Q))))
    (I : QG.Canonical.BH.Inputs B) (hR : 0 < R) (m : ℕ) (v : Letters.E)
    (hTransfer : I.released.transfers R hR (loadTime R) (arrival A i R h v) m) :
    let P := I.released.placement R
    let read := QG.Scalar.Binding.coefficientIso P.output
    let target := releasedArrivalTarget I hR m v hTransfer
    (∑ a, ‖S (joinRemovalFrom V U (receiptCappedPhysicalArrivalDigits V (arrival A i R h v)) a -
        receiptCappedRemovalFromTests V U (fun k j =>
          ⟪read (f.stopped.symm (receiptCappedRemovedModeTest V U k j)), target⟫_ℂ) a)‖ ^ 2) ≤
      (‖S‖ ^ 2 * V.oldReceipt.cap) * (3 * (R ^ m)⁻¹) := by
  intro P read target
  obtain ⟨comparison, hError, hTest⟩ :=
    receiptCappedArrival_of_canonicalRelease V U I hR m v hTransfer
  have hRead := receiptCappedRemovalFromTests_eq V U comparison
  simp_rw [hTest] at hRead
  rw [hRead]
  exact (joinRemovalFrom_receiptCappedPhysicalArrival_difference_le V U S _ _).trans
    (mul_le_mul_of_nonneg_left hError (by positivity))


end QG.Scalar.Records
