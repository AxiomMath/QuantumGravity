import QG.Scalar.Geometry.CalibrationNative.PhysicalClockDeepSlope
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationEnergy

/-! The actual fitted launch slope from the retained native rows at unit ADM mass. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson
open Canonical.BH (FittedPath fitted native)
open QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover
  (fittedSchedule_sub_common_le_of_nativeResiduals)
open private normAmp_toEnergy_low from QG.Scalar.Geometry.CalibrationNative.PhysicalClockDeepSlope
open private dyadicGate_deriv_sq_zero from QG.Scalar.Integration.Operations.DyadicSquareGates

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- On each contributing native stage, price the retained derivative by
the dyadic radius and compare the center value with unit reference ADM mass. -/
def RegisteredLaunchRows {J : ℝ} {a : Canonical.BH.Pair J} {s : Schedule}
    (P : FittedPath s a) : Prop :=
  ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
    ∀ v, Annular v →
      (∀ k : Space3, ((R ^ (7 + 3 : ℕ))⁻¹)^2 / units.hbar ≤ ‖k‖ → v k = 0) →
      ∀ j, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
        ∃ g : ℝ,
          HasDerivAt (fun τ : ℝ => (r j / R) * P.symbols.energy j
            (native R j (P.z i R t + τ • toEnergy units v))) g 0 ∧
          |g - 2 * (pairAmp (P.z i R t) (toEnergy units v)).re| ≤
            r j * normAmp (P.z i R t)^4 * (R ^ (7 + 3 : ℕ))⁻¹ * normAmp v ∧
          |(r j / R) * P.symbols.energy j (native R j (P.z i R t)) - 1| ≤
            e₀ (P.z i R t)

/-- The native retained slopes and the unit ADM comparison give the low-frequency
derivative required by the launch comparison. The dyadic window derivative is paid at the
actual fitted center energy. -/
theorem registeredLaunchSlope {J : ℝ} {a : Canonical.BH.Pair J} {s : Schedule}
    (P : FittedPath s a) (hχ : s.χ = dyadicGate s.floor)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (hRows : RegisteredLaunchRows P) :
    ∃ L ≥ (0 : ℝ), ∀ i : Bool, ∀ᶠ R in atTop,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ v, Annular v →
        (∀ k : Space3, ((R ^ (7 + 3 : ℕ))⁻¹)^2 / units.hbar ≤ ‖k‖ → v k = 0) →
        ∃ z : ℝ, HasDerivAt
          (fun τ : ℝ => fitted s P.symbols R (P.z i R t + τ • toEnergy units v)) z 0 ∧
          |z| ≤ L * R^(7 : ℕ) * (R ^ (7 + 3 : ℕ))⁻¹ * normAmp v := by
  obtain ⟨C, hC, hGate⟩ := dyadicGate_deriv_sq_sum_le
  obtain ⟨b, hb, hFloor⟩ := launchCentres_clock_energy_floor P
  let M : ℝ := 162 * 9^4
  refine ⟨M + 18 * (1 + C), by dsimp [M]; positivity, fun i => ?_⟩
  filter_upwards [hFloor, hRows i, fittedPath_activation_xNorm_le P 0 hCost i,
    eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (2 * r s.floor / b)]
    with R hFloorR hRowsR hAmp hR hStart t ht v hv hLow
  let y := P.z i R t
  let u := toEnergy units v
  let V := (R ^ (7 + 3 : ℕ))⁻¹
  let ρ := V^2 / units.hbar
  let d₀ := 2 * (pairAmp y u).re
  let m (τ : ℝ) := 1 + τ * d₀
  let e := R * e₀ y
  let w (j : ℕ) (E : ℝ) := s.χ j E ^ 2
  let η := M * R^(7 : ℕ) * V * normAmp v
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hρ : Real.sqrt (units.hbar * ρ) = V := by
    rw [show units.hbar * ρ = V^2 by dsimp [ρ]; field_simp [units.quantum.ne'],
      Real.sqrt_sq hV]
  have hLowρ : ∀ k : Space3, ρ ≤ ‖k‖ → v k = 0 := hLow
  obtain ⟨hu, hU⟩ := normAmp_toEnergy_low hv.1 hLowρ
  rw [hρ] at hU
  obtain ⟨hy, _, hyb⟩ := hFloorR y ⟨i, t, ht, Or.inl rfl⟩
  have hyN : normAmp y ≤ 9 * R := by
    simpa only [y, xNorm_zero_eq_normAmp] using hAmp t ht
  have hBig : 2 * r s.floor < e :=
    ((div_lt_iff₀ hb).mp hStart).trans_le (mul_le_mul_of_nonneg_left hyb hR₀.le)
  have he : 0 < e := (show 0 ≤ 2 * r s.floor by unfold r; positivity).trans_lt hBig
  have hEnergy : e₀ y ≤ 81 * R^2 := by
    calc
      e₀ y = normAmp y^2 := rfl
      _ ≤ (9 * R)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hyN 2
      _ = _ := by ring
  have hRowsAt := hRowsR t ht v hv hLow
  have hNative (j : ℕ) (hj : e ∈ tsupport (s.χ j)) :
      ∃ g : ℝ, HasDerivAt (fun τ : ℝ =>
        (r j / R) * P.symbols.energy j (native R j (y + τ • u))) g 0 ∧
        |g - d₀| ≤ η := by
    obtain ⟨g, hg, hPrice, _⟩ := hRowsAt j hj
    have hHi : r j ≤ 162 * R^3 := by
      calc
        _ ≤ 2 * e := by linarith only [((s.support j).2.1 hj).1]
        _ ≤ 2 * (R * (81 * R^2)) := by dsimp [e]; gcongr
        _ = _ := by ring
    have hCoeff : r j * normAmp y^4 ≤ M * R^(7 : ℕ) := by
      calc
        _ ≤ (162 * R^3) * (9 * R)^4 :=
          mul_le_mul hHi (pow_le_pow_left₀ (Real.sqrt_nonneg _) hyN 4)
            (pow_nonneg (Real.sqrt_nonneg _) _) (by positivity)
        _ = _ := by dsimp [M]; ring
    exact ⟨g, hg, hPrice.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCoeff hV) (Real.sqrt_nonneg _))⟩
  choose g hg using fun j =>
    Classical.em (e ∈ tsupport (s.χ j)) |>.elim
      (fun hj => let ⟨g, hg⟩ := hNative j hj; Exists.intro g (fun _ => hg))
      (fun hj => Exists.intro 0 (fun h => (hj h).elim))
  have hm : HasDerivAt m d₀ 0 := by
    simpa only [m, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const d₀).const_add 1
  have hm₀ : m 0 = 1 := by simp [m]
  obtain ⟨N, D, hD, hResidual⟩ := fittedSchedule_sub_common_le_of_nativeResiduals
    s P.symbols R y u hy hu hBig m hm g (η := η) hg
  have hw₀ (j : ℕ) (hj : s.χ j e = 0) : deriv (w j) e = 0 := by
    change deriv (fun t => s.χ j t ^ 2) e = 0
    rw [hχ]
    exact dyadicGate_deriv_sq_zero (by rwa [hχ] at hj)
  have hDyad : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hDyad.eventually (eventually_gt_atTop (2 * e)))
  have hSummable : Summable (fun j => |deriv (w j) e|) := by
    refine summable_of_ne_finset_zero (s := Finset.range K) fun j hj => ?_
    have hOff : s.χ j e = 0 := by
      by_contra hn
      have hs := ((s.support j).2.1 (subset_tsupport _ hn)).1
      linarith only [hs, hK j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))]
    rw [hw₀ j hOff, abs_zero]
  have hWindow : (∑ j ∈ Finset.range N, |deriv (w j) e| *
      |(r j / R) * P.symbols.energy j (native R j y) - m 0|) ≤ C / R := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, |deriv (w j) e| * e₀ y := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : s.χ j e = 0
        · simp [hw₀ j hj]
        · rw [hm₀]
          obtain ⟨_, _, _, hValue⟩ := hRowsAt j (subset_tsupport _ hj)
          exact mul_le_mul_of_nonneg_left hValue (abs_nonneg _)
      _ ≤ (∑' j, |deriv (w j) e|) * e₀ y := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Summable.sum_le_tsum _ (fun j _ => abs_nonneg _) hSummable) (sq_nonneg _)
      _ ≤ (C / e) * e₀ y := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa only [w, hχ] using hGate s.floor e he
      _ = C / R := by
        have hye : e₀ y ≠ 0 := fun h => he.ne' (by simp [e, h])
        dsimp only [e]
        field_simp
  have hBoundD : |D| ≤ η + C * |d₀| := by
    change |D| ≤ η + |R * d₀| * (∑ j ∈ Finset.range N, |deriv (w j) e| * _) at hResidual
    refine hResidual.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left hWindow (abs_nonneg (R * d₀))) η).trans_eq ?_)
    rw [abs_mul, abs_of_pos hR₀]
    congr 1
    field_simp
  have hBoundFree : |d₀| ≤ 18 * R * (V * normAmp v) := by
    calc
      _ ≤ 2 * (normAmp y * normAmp u) := by
        dsimp only [d₀]
        rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (pair_bound hy hu))
          (by norm_num)
      _ ≤ 2 * ((9 * R) * (V * normAmp v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hyN hU (Real.sqrt_nonneg _) (by positivity))
          (by norm_num)
      _ = _ := by ring
  refine ⟨D + d₀, (hD.add hm).congr_of_eventuallyEq
    (.of_forall fun τ => (sub_add_cancel _ _).symm), ?_⟩
  have hPow : R ≤ R^(7 : ℕ) := le_self_pow₀ hR (by decide)
  have hOneC : 0 ≤ 1 + C := add_nonneg zero_le_one hC
  calc
    _ ≤ η + (1 + C) * |d₀| := by
      linarith only [abs_add_le D d₀, hBoundD]
    _ ≤ η + (1 + C) * (18 * R * (V * normAmp v)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hBoundFree hOneC) η
    _ ≤ η + (1 + C) * (18 * R^(7 : ℕ) * (V * normAmp v)) := by
      gcongr
      exact mul_nonneg hV (Real.sqrt_nonneg _)
    _ = _ := by
      dsimp only [η, V]
      ring

end QG.Scalar.Integration
