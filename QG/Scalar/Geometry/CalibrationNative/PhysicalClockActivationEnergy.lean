import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockOccupation

/-! Paid reference energy controls the fitted centers throughout activation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel Boson
open ScalarModel.BH (units activation Schedule r e₀)
open QG.Canonical.BH
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Integration (ScheduleInputs)
open QG.Canonical.BH.RegularFlow
open private activation_relative_le_dyad from QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps

private theorem exists_activation_upper_dyad {R : ℝ} (hR : 1 ≤ R) :
    ∃ j : ℕ, 4 * R ≤ r j ∧ r j ≤ 8 * R := by
  have hAt : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have h : ∃ j, 4 * R ≤ r j := (hAt.eventually_ge_atTop _).exists
  have hpos : Nat.find h ≠ 0 := by
    intro he
    have hh := Nat.find_spec h
    rw [he, r, pow_zero] at hh
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hUpper : r j < 4 * R := not_le.mp (Nat.find_min h (by omega))
  refine ⟨j+1, ?_, ?_⟩
  · simpa only [← Nat.succ_eq_add_one, ← hj] using Nat.find_spec h
  · rw [r, pow_succ, ← r]
    linarith

/-- The paid order-`p` reference row transfers to the fitted orbit on the
full moving activation interval. The estimate uses energy accuracy at
order `p` and has no ordinary-amplitude premise. -/
theorem fittedPath_activation_xNorm_le {J : ℝ} {a : Pair J} {s : Schedule}
    (P : FittedPath s a) (p : ℕ)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s p j
      (r j ^ ScheduleInputs.exponent (s.m j))) :
    ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      xNorm p (P.z i R t) ≤ 9 * R := by
  intro i
  have hStage := PhysicalNumberWindow.relevant_stage_eventually (L := 1) zero_lt_one hCost
  filter_upwards [hStage, P.follows i, P.accuracy i p 0, eventually_ge_atTop (1 : ℝ)] with
    R hStage hMotion hAccuracy hR t ht
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨j, hJ, hJ'⟩ := exists_activation_upper_dyad hR
  have hj₁ : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have ht' : t ∈ Icc 0 (200 * s.h (j+4)) := by
    refine ⟨ht.1, ht.2.trans ?_⟩
    exact activation_relative_le_dyad hR₀ s
      (hK := hJ.trans (pow_right_mono₀ (by norm_num) (show j ≤ j+4 by omega)))
  have hExp : ScheduleInputs.exponent (s.m j) ≤ 1 := by
    unfold ScheduleInputs.exponent
    apply (div_le_iff₀ (by positivity : 0 < ((s.m j : ℝ) + 16)^2)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) (s.m j)]
  have hPaid := (hStage j (by rw [div_one]; linarith) i t ht').2
  have hRef : xNorm p (referencePath a i t) ≤ r j :=
    hPaid.trans ((Real.rpow_le_rpow_of_exponent_le hj₁ hExp).trans_eq (Real.rpow_one _))
  have hDiff : xNorm p (P.z i R t - referencePath a i t) ≤ 1 := by
    simpa only [referencePath, pow_zero, inv_one] using hAccuracy t ht
  have hRefX := ((a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)).2.1 p
  have hDiffX := Dirichlet.x_sub ((hMotion t ht).1 p) hRefX
  have hSum := xNorm_add_le hDiffX hRefX
  rw [sub_add_cancel] at hSum
  change xNorm p (P.z i R t) ≤ xNorm p (P.z i R t - referencePath a i t) +
    xNorm p (referencePath a i t) at hSum
  linarith only [hSum, hDiff, hRef, hJ', hR]

end QG.Scalar.Geometry
