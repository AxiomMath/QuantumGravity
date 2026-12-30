import QG.Scalar.Integration.Operations.RegisteredReferenceSchedule

/-! The earlier regular bandwidth and its meeting neighbours fit into
every fixed clock price on the later dyadic starts. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually
  from QG.Scalar.Integration.Operations.DyadicClockMesh

variable {A : ScheduleInputs} {J : ℝ} {a : Canonical.BH.Pair J}
    (S : StageSchedule A) (C : StageSchedule (registeredReferenceInputs a S))

/-- Every fixed power of the earlier band is paid directly by the clock
cap. The exact integer quotient in the bandwidth is kept. -/
theorem StageSchedule.regularBand_paid (k : ℕ) :
    ∀ᶠ j in atTop, S.regularBand j ^ k ≤ r j ^ ScheduleInputs.exponent (C.dyadicDepth j) := by
  have hPace := S.withTests_eventually (fun n => (n + 16)^3)
    (test := registeredReferenceTest a) (hTest := registeredReferenceTest_eventually a) C
  filter_upwards [S.regularBand_eventually, StageSchedule.dyadicDepth_eventually C,
    radialDyad_tendsto.eventually hPace,
    (C.indexTop.comp radialDyad_tendsto).eventually_ge_atTop k] with j he hm h hK
  have hDepth : k * (C.dyadicDepth j + 16)^2 ≤ S.dyadicDepth j := by
    rw [hm]
    have hkn : k ≤ C.index (r j) + 16 := hK.trans (Nat.le_add_right _ _)
    calc
      _ ≤ (C.index (r j) + 16)^3 := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ hkn
      _ ≤ S.index (r j) := h.1
      _ ≤ _ := le_max_right _ _
  have hp : 0 < r j := by unfold r; positivity
  let D := (C.dyadicDepth j + 16)^2
  have hD : D ≠ 0 := by unfold D; positivity
  have hEq : (r j ^ ScheduleInputs.exponent (C.dyadicDepth j)) ^ D = r j := by
    rw [← Real.rpow_mul_natCast hp.le]
    unfold D ScheduleInputs.exponent
    push_cast
    rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  rw [he]
  apply (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hp.le _) hD).mp
  rw [hEq, ← pow_mul, ← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact (Nat.mul_le_mul_left _ hDepth).trans (Nat.div_mul_le_self _ _)

/-- Every earlier band meeting a real-radius window obeys the price
of every other meeting window, including the two sides of a jump. -/
theorem StageSchedule.regularBand_paid_across (p : ℕ → ℕ)
    (hStart : ∀ n, S.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1)) (k : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ i, active R i → ∀ j, active R j →
      S.regularBand i ^ k ≤ r j ^ ScheduleInputs.exponent (C.dyadicDepth j) := by
  have hPaid := QG.Scalar.Geometry.eventually_active_stage_of_eventually
    ((S.regularBand_paid C (3 * k)).mono fun _ h _ _ => h)
  filter_upwards [S.regularBand_active p hStart hGap, hPaid] with R hNear hR i hi j hj
  refine (pow_le_pow_left₀ (S.regularBand_slow.2.2 i).le (hNear i hi j hj) k).trans ?_
  rw [← pow_mul]
  exact hR j hj

/-- At each new start both adjacent physical stages carry all the old
tests and all the Fourier tests on the common reference paths. -/
theorem StageSchedule.registeredReferenceTransition (n : ℕ) :
    let R := C.start (n + 1)
    (n + 1 + 16)^3 ≤ S.index R ∧ A.stage n R ∧ A.stage (n + 1) R ∧
    ∀ j ≤ n + 2, A.test j R ∧ A.overlap j R ∧ registeredReferenceTest a j R := by
  obtain ⟨hPace, hTests⟩ := S.withTests_atTransition (fun n => (n + 16)^3)
    (test := registeredReferenceTest a) (hTest := registeredReferenceTest_eventually a) C n
  have hOld {m : ℕ} {R : ℝ} (hm : (registeredReferenceInputs a S).stage m R) : A.stage m R :=
    ⟨hm.1, fun k hk => ⟨(hm.2.1 k hk).1.1, (hm.2.1 k hk).2⟩, hm.2.2⟩
  exact ⟨hPace, hOld (C.atTransition n).1, hOld (C.atTransition n).2, hTests⟩

end QG.Scalar.Integration
