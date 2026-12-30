import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedDepthSchedule
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockAnnularSlope

/-! Compact physical dates and positive native dilations on every
contributing energy dyad. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.ClockMargins
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (clock_ratio_of_support)
open private activation_relative_le_dyad from QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps

set_option maxHeartbeats 850000

private theorem energyGate_depth_le {m : ℕ → ℕ} (hStep : ∀ j, m (j + 1) ≤ m j + 1)
    (j q : ℕ) : m (j + q) ≤ m j + q := by
  induction q with
  | zero => simp
  | succ q ih =>
    simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using (hStep (j + q)).trans (Nat.add_le_add_right ih 1)

/-- The two reference branches determine a finite compact date window and
one positive compact dilation interval at each depth, before selecting
the dyadic starts or the fitted path. The entire support of the fitted
energy gate is admitted, including the dyads outside the radius window. -/
def RegularEnergyGateChartBounds {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (k : ℕ) (H : ℕ → ℝ) : Prop :=
      ∀ (s : Schedule)
        (_hStep : ∀ j, s.m (j + 1) ≤ s.m j + 1)
        (_hHeight : ∀ j, s.h j ≤ max 100 (s.m j : ℝ)),
        ∀ (P : FittedPath s a) (i : Bool), ∀ᶠ R in atTop,
          ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j,
            R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
            ((a.ref i).evolution.launch 8 + t) ∈ regularEnergyActivationDates a (s.m j + k) i ∧
            R / r j ∈ Icc (H (s.m j))⁻¹ (H (s.m j)) ∧
            (R / r j)⁻¹ ∈ Icc (H (s.m j))⁻¹ (H (s.m j))

/-- The positive scale and compact date bounds can be fixed before choosing
the preparation tolerance and the dyadic starts. -/
theorem exists_regularEnergyGateChartBounds {J : ℝ} (a : QG.Canonical.BH.Pair J) :
    ∃ k : ℕ, ∃ H : ℕ → ℝ, (∀ n, 4 ≤ H n) ∧ RegularEnergyGateChartBounds a k H := by
  have hRef (i : Bool) :=
    continuation_clock_energy_floor (a.ref i).evolution ((a.ref i).evolution.launch 8)
  choose b hb hFloor using hRef
  let c := min (b false) (b true) / 4
  have hc : 0 < c := div_pos (lt_min (hb false) (hb true)) (by norm_num)
  have hcRef (i : Bool) : 4 * c ≤ b i := by
    have h (i : Bool) : min (b false) (b true) ≤ b i := by cases i <;> simp
    dsimp only [c]
    linarith only [h i]
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k, hk⟩ := (hr.eventually_ge_atTop (4 * (2 / c))).exists
  have hCompact (n : ℕ) (i : Bool) : IsCompact (regularEnergyActivationDates a (n + k) i) :=
    isCompact_Icc
  choose M hM hCap using fun n i =>
    continuation_compact_xNorm_bound (a.ref i).evolution (hCompact n i) 0
  let C (n : ℕ) := max (M n false) (M n true)
  let H (n : ℕ) := max 4 (max (2 / c) (2 * (C n + 1)^2))
  refine ⟨k, H, fun _ => le_max_left _ _, ?_⟩
  intro s hStep hHeight P i
  filter_upwards [eventually_ge_atTop (max 1 ((Real.sqrt c)⁻¹)), P.follows i, P.accuracy i 0 1]
    with R hR hMotion hAcc t ht j hj
  let Y := P.z i R t
  let B := (a.ref i).evolution
  let τ := B.launch 8 + t
  let L := R / r j
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hL : 0 < L := div_pos hR₀ (by unfold r; positivity)
  have hY : X 0 Y := (hMotion t ht).1 0
  have hB : X 0 (B.y τ) := (B.lift τ).2.1 0
  have hSmall : R⁻¹ ≤ Real.sqrt c := by
    rw [← inv_inv (Real.sqrt c)]
    exact inv_anti₀ (inv_pos.mpr (Real.sqrt_pos.2 hc)) ((le_max_right _ _).trans hR)
  have hDiff : X 0 (Y - B.y τ) := x_sub hY hB
  have hErr : xNorm 0 (Y - B.y τ) ≤ R⁻¹ := by simpa only [Y, B, τ, pow_one] using hAcc t ht
  have hReference : 4 * c ≤ e₀ (B.y τ) :=
    (hcRef i).trans (hFloor i τ (le_add_of_nonneg_right ht.1))
  have hReferenceNorm : 2 * Real.sqrt c ≤ xNorm 0 (B.y τ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (xNorm_nonneg _ _)
    rw [xNorm_zero_eq_normAmp, mul_pow, Real.sq_sqrt hc.le]
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hReference
  have hFloorY : c ≤ e₀ Y := by
    have h := xNorm_add_le hY (x_sub hB hY)
    have hOpp : B.y τ - Y = (-1 : ℝ) • (Y - B.y τ) := by
      rw [neg_smul, one_smul, neg_sub]
    rw [show Y + (B.y τ - Y) = B.y τ by abel, hOpp, xNorm_smul _ hDiff,
      abs_neg, abs_one, one_mul] at h
    have hYNorm : Real.sqrt c ≤ xNorm 0 Y :=
      by linarith only [h, hReferenceNorm, hErr, hSmall]
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hYNorm 2
    simpa only [Real.sq_sqrt hc.le, xNorm_zero_eq_normAmp, e₀] using hSq
  obtain ⟨hLTop, hLInv⟩ := clock_ratio_of_support hR₀ hj hc hFloorY
  have hRj : 4 * R ≤ r (j + k) := by
    rw [show r (j + k) = r j * r k by unfold r; rw [pow_add]]
    have hj₀ : 0 < r j := by unfold r; positivity
    have h := (div_le_iff₀ hj₀).1 hLTop
    calc
      _ ≤ r j * (4 * (2 / c)) := by linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left hk hj₀.le
  have hDepth : s.m (j + k) ≤ s.m j + k := energyGate_depth_le hStep j k
  have hHeight' : s.h (j + k) ≤ max 100 (s.m j + k + 1 : ℝ) := by
    exact (hHeight (j+k)).trans (max_le_max le_rfl
      ((by exact_mod_cast hDepth : (s.m (j + k) : ℝ) ≤ s.m j + k).trans
        (le_add_of_nonneg_right zero_le_one)))
  have hDate : τ ∈ regularEnergyActivationDates a (s.m j + k) i := by
    have hTime := (activation_relative_le_dyad hR₀ s hRj).trans
      (mul_le_mul_of_nonneg_left hHeight' (by norm_num : 0 ≤ (200 : ℝ)))
    refine ⟨le_add_of_nonneg_right ht.1, add_le_add_right (ht.2.trans ?_) _⟩
    exact hTime.trans_eq (by push_cast; ring)
  have hCapB : xNorm 0 (B.y τ) ≤ C (s.m j) :=
    (hCap (s.m j) i τ hDate).trans (by cases i <;> simp [C])
  have hCapY : xNorm 0 Y ≤ C (s.m j) + 1 := by
    have h := xNorm_add_le hDiff hB
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add (hErr.trans (inv_le_one_of_one_le₀ hR₁)) hCapB).trans_eq (add_comm ..))
  have hMass : e₀ Y ≤ (C (s.m j) + 1)^2 := by
    simpa only [xNorm_zero_eq_normAmp, e₀] using
      pow_le_pow_left₀ (xNorm_nonneg 0 Y) hCapY 2
  have hUpper : L ≤ H (s.m j) := hLTop.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hInverse : L⁻¹ ≤ H (s.m j) :=
    hLInv.trans ((mul_le_mul_of_nonneg_left hMass (by norm_num)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨hDate, ⟨by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hL) hInverse, hUpper⟩,
    ⟨inv_anti₀ hL hUpper, hInverse⟩⟩

end QG.Scalar.Fields
