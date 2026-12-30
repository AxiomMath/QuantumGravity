import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordCutEstimate
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryDriftSurvival
import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreTransport

/-! Stopped clipping and exponential tails for the original word paths. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.MainPrefix

open MainMassDrift MainMassTruncation
open private consEquiv consEquiv_apply pathWeight_ofReal_total transition_ofReal_total
  transition_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private clippedDebit_bounded from QG.Scalar.BlackHoles.Microscopic.Residence.MainMassTruncation

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The event mass under the full original word law. -/
def eventMass (g : Gates F d) (n m : ℕ) (event : WordPath n → Prop) : ℝ≥0∞ :=
  ∑' w, if event w then ENNReal.ofReal (pathWeight g n m w) else 0

theorem eventMass_le (g : Gates F d) (n m : ℕ) {a b : WordPath n → Prop}
    (h : ∀ w, 0 < pathWeight g n m w → a w → b w) :
    eventMass g n m a ≤ eventMass g n m b := by
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hp : 0 < pathWeight g n m w
  · by_cases ha : a w
    · simp [ha, h w hp ha]
    · simp [ha]
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp)]

theorem eventMass_or (g : Gates F d) (n m : ℕ) (a b : WordPath n → Prop) :
    eventMass g n m (fun w => a w ∨ b w) ≤ eventMass g n m a + eventMass g n m b := by
  rw [eventMass, eventMass, eventMass, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases ha : a w <;> by_cases hb : b w <;> simp [ha, hb]

private theorem eventMass_le_one (g : Gates F d) (n m : ℕ) (event : WordPath n → Prop) :
    eventMass g n m event ≤ 1 := by
  refine (ENNReal.tsum_le_tsum (fun w => ?_)).trans_eq (pathWeight_ofReal_total g n m)
  split_ifs <;> simp

private theorem eventMass_cons (g : Gates F d) (n m : ℕ) (event : WordPath (n + 1) → Prop) :
    eventMass g (n + 1) m event = ∑' a : IdleLaw.Word, ENNReal.ofReal (transition g m a) *
      eventMass g n (m - index a) (fun w => event (Fin.cons a w)) := by
  unfold eventMass
  rw [← (consEquiv n).tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  simp only [consEquiv_apply, pathWeight, Fin.cons_zero, Fin.tail_cons,
    ENNReal.ofReal_mul (transition_nonneg g m a), mul_ite, mul_zero]

/-- Some visit up to this horizon, including the initial value, reaches the
level ε in the cumulative sum of the supplied innovations. -/
def innovationHit (kick : ℕ → IdleLaw.Word → ℝ) (ε : ℝ) :
    (n m : ℕ) → ℝ → WordPath n → Prop
  | 0, _, y, _ => ε ≤ y
  | n + 1, m, y, w =>
    ε ≤ y ∨ innovationHit kick ε n (m - index (w 0)) (y + kick m (w 0)) (Fin.tail w)

private theorem contact_mgf_to_ennreal (g : Gates F d) (m : ℕ)
    (f : IdleLaw.Word → ℝ) {b C : ℝ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ C)
    (h : (∑' a, transition g m a * f a) ≤ b) :
    (∑' a, ENNReal.ofReal (transition g m a) * ENNReal.ofReal (f a)) ≤ ENNReal.ofReal b := by
  have hsum := (transition_hasSum_one g m (dimension_pos d m)).summable.mul_right C
  have hnn (a) := mul_nonneg (transition_nonneg g m a) (hf a).1
  have hs := Summable.of_nonneg_of_le hnn
    (fun a => mul_le_mul_of_nonneg_left (hf a).2 (transition_nonneg g m a)) hsum
  simp_rw [← ENNReal.ofReal_mul (transition_nonneg g m _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs]
  exact ENNReal.ofReal_le_ofReal h

/-- The maximal exponential argument on the walk. The remaining horizon pays for the
uncrossed path; a path that has crossed pays one. -/
theorem eventMass_innovationHit_le (g : Gates F d) (kick : ℕ → IdleLaw.Word → ℝ)
    {θ κ ε : ℝ} (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (hmgf : ∀ m, (∑' a, ENNReal.ofReal (transition g m a) *
      ENNReal.ofReal (Real.exp (θ * kick m a))) ≤ ENNReal.ofReal (Real.exp κ))
    (n m : ℕ) (y : ℝ) (hy : y < ε) :
    eventMass g n m (innovationHit kick ε n m y) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * κ + θ * (y - ε))) := by
  induction n generalizing m y with
  | zero =>
    simp [eventMass, innovationHit, not_le.mpr hy]
  | succ n ih =>
    rw [eventMass_cons]
    let u := Real.exp ((n : ℝ) * κ + θ * (y - ε))
    have htail (a : IdleLaw.Word) :
        eventMass g n (m - index a) (innovationHit kick ε n (m - index a) (y + kick m a)) ≤
          ENNReal.ofReal (u * Real.exp (θ * kick m a)) := by
      rw [← Real.exp_add]
      have heq : (↑n * κ + θ * (y - ε)) + θ * kick m a =
          (↑n * κ + θ * (y + kick m a - ε)) := by ring
      rw [heq]
      by_cases ha : y + kick m a < ε
      · exact ih _ _ ha
      · apply (eventMass_le_one ..).trans
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) hκ)
          (mul_nonneg hθ (sub_nonneg.mpr (le_of_not_gt ha)))))
    simp only [innovationHit, Fin.cons_zero, Fin.tail_cons, not_le.mpr hy, false_or]
    calc
      _ ≤ ∑' a : IdleLaw.Word, ENNReal.ofReal (transition g m a) *
          ENNReal.ofReal (u * Real.exp (θ * kick m a)) := ENNReal.tsum_le_tsum fun a =>
        mul_le_mul_of_nonneg_left (htail a) zero_le
      _ = ENNReal.ofReal u * ∑' a : IdleLaw.Word, ENNReal.ofReal (transition g m a) *
          ENNReal.ofReal (Real.exp (θ * kick m a)) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro a
        rw [ENNReal.ofReal_mul (show 0 ≤ u from Real.exp_nonneg _)]
        exact mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal u * ENNReal.ofReal (Real.exp κ) := mul_le_mul_of_nonneg_left (hmgf m) zero_le
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        push_cast
        ring

/-- At least one specified row rejection before the given horizon. -/
def rejected (reject : ℕ → IdleLaw.Word → Prop) : (n m : ℕ) → WordPath n → Prop
  | 0, _, _ => False
  | n + 1, m, w =>
    reject m (w 0) ∨ rejected reject n (m - index (w 0)) (Fin.tail w)

theorem eventMass_rejected_le (g : Gates F d) (reject : ℕ → IdleLaw.Word → Prop)
    {η : ℝ≥0∞} (hrow : ∀ m, (∑' a, if reject m a then ENNReal.ofReal (transition g m a) else 0) ≤ η)
    (n m : ℕ) :
    eventMass g n m (rejected reject n m) ≤ n * η := by
  induction n generalizing m with
  | zero => simp [eventMass, rejected]
  | succ n ih =>
    rw [eventMass_cons]
    calc
      _ ≤ ∑' a : IdleLaw.Word, ((if reject m a then ENNReal.ofReal (transition g m a) else 0) +
          ENNReal.ofReal (transition g m a) * (n * η)) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : reject m a
        · rw [ite_eq_left ha]
          exact ((mul_le_mul_of_nonneg_left (eventMass_le_one ..) zero_le).trans_eq (mul_one _)).trans le_self_add
        · simp only [ha, ite_false, zero_add]
          apply mul_le_mul_of_nonneg_left _ zero_le
          simpa only [rejected, Fin.cons_zero, Fin.tail_cons, ha, false_or] using ih (m - index a)
      _ ≤ _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, transition_ofReal_total, one_mul, Nat.cast_succ,
          add_mul, one_mul, add_comm _ η]
        exact add_le_add (hrow m) le_rfl

/-- The clipped mass innovation is centered at each main source and
set to zero at all other sources. -/
def mainKick (g : Gates F d) (C : ℝ) (m : ℕ) (a : IdleLaw.Word) : ℝ :=
  if main d m then centeredClippedDebit g m s.2.1 C a else 0

/-- The literal original contact is rejected only at a main source
that emits a debit larger than the clipping radius. -/
def mainReject (d : Mesh s) (C : ℝ) (m : ℕ) (a : IdleLaw.Word) : Prop :=
  main d m ∧ C < scaledDebit s s.2.1 a

theorem mainKick_mgf_le (g : Gates F d) (hs : 0 ≤ spacing s) (hM : 0 ≤ s.2.1)
    {C : ℝ} (hC : 0 ≤ C) (m : ℕ) (θ : ℝ) :
    (∑' a, ENNReal.ofReal (transition g m a) * ENNReal.ofReal (Real.exp (θ * mainKick g C m a))) ≤
      ENNReal.ofReal (Real.exp ((C / 2)^2 * θ^2 / 2)) := by
  by_cases hm : main d m
  · have hmgf := StationaryFirstZeroTrace.contact_centered_exponential_le g m
      (fun a => -clippedDebit s s.2.1 C a) (neg_nonpos.mpr hC)
      (fun a => by
        obtain ⟨hlo, hhi⟩ := clippedDebit_bounded hs hM hC a
        exact ⟨neg_le_neg hhi, neg_nonpos.mpr hlo⟩) θ
    have hmean : (∑' a, transition g m a * -clippedDebit s s.2.1 C a) =
        -clippedMean g m s.2.1 C := by
      simp_rw [mul_neg, tsum_neg, clippedMean, mul_comm (transition g m _)]
    simp only [hmean, sub_neg_eq_add, zero_add] at hmgf
    refine contact_mgf_to_ennreal g m _ (C := Real.exp (|θ| * C))
      (fun a => ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr ?_⟩) ?_
    · exact (le_abs_self _).trans (by
        rw [abs_mul, mainKick, ite_eq_left hm]
        exact mul_le_mul_of_nonneg_left ((centeredClippedDebit_control g hs hM hC m).1 a) (abs_nonneg θ))
    · simpa only [mainKick, ite_eq_left hm, centeredClippedDebit, neg_add_eq_sub] using hmgf
  · simp only [mainKick, ite_eq_right hm, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one,
      transition_ofReal_total]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

theorem mainReject_row_le (g : Gates F d) (C : ℝ) {η : ℝ≥0∞}
    (hrow : ∀ m, main d m → upperDebitProbability g m s.2.1 C ≤ η) (m : ℕ) :
    (∑' a, if mainReject d C m a then ENNReal.ofReal (transition g m a) else 0) ≤ η := by
  by_cases hm : main d m
  · refine le_trans ?_ (hrow m hm)
    unfold upperDebitProbability
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases ha : C < scaledDebit s s.2.1 a <;>
      simp [mainReject, hm, upperDebitIndicator, ha]
  · simp [mainReject, hm]

end QG.Scalar.Microscopic.MainPrefix
