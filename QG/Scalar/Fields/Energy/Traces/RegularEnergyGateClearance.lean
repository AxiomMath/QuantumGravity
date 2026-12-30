import QG.Scalar.Geometry.CalibrationNative.PhysicalClockAnnularSlope

/-! The shrinking physical ray lies below the admissible clearance
of each contributing dyad. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Scalar.Geometry
open QG.Scalar.Integration (ScheduleInputs)
open NativeCoefficientPlacedCover (clock_ratio_of_support)
open NativeFractionFit (launchCentres)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option maxHeartbeats 650000

/-- A positive native clearance with inverse price at most the dyadic
radius suffices for the original shrinking launch test. The bound is
uniform over the moving activation slab and all contributing dyads. -/
theorem regularEnergyGate_launch_clearance {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (c : ℕ → ℝ) (hClear : ∀ᶠ j in atTop, 0 < c j ∧ (c j)⁻¹ ≤ r j)
    (i : Bool) (q : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j,
      R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
      (((R ^ (q+3))⁻¹)^2 / units.hbar) / (R / r j) ≤ c j := by
  obtain ⟨u, hu, hFloor⟩ := launchCentres_clock_energy_floor P
  obtain ⟨N, hN⟩ := eventually_atTop.mp hClear
  filter_upwards [hFloor, fittedPath_activation_xNorm_le P 0 hCost i,
    eventually_ge_atTop (max (max 1 (2 * r N / u)) ((162 * 162 : ℝ) / units.hbar))]
    with R hFloor hAmp hR t ht j hj
  let y := P.z i R t
  let L := R / r j
  have hR₁ : 1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hj₀ : 0 < r j := by unfold r; positivity
  have hL : 0 < L := div_pos hR₀ hj₀
  have hy : u ≤ e₀ y := (hFloor _ ⟨i,t,ht,Or.inl rfl⟩).2.2
  obtain ⟨hLHi, hLInv⟩ := clock_ratio_of_support hR₀ hj hu hy
  have hLower : r N ≤ r j := by
    have hNR := (div_le_iff₀ hu).mp (((le_max_right _ _).trans (le_max_left _ _)).trans hR)
    have hNR' := (div_le_iff₀ hj₀).mp hLHi
    apply le_of_mul_le_mul_right _ (by norm_num : (0 : ℝ) < 2)
    calc
      r N * 2 = 2 * r N := mul_comm ..
      _ ≤ R * u := hNR
      _ ≤ ((2 / u) * r j) * u := mul_le_mul_of_nonneg_right hNR' hu.le
      _ = r j * 2 := by field_simp
  have hMonotone : StrictMono r := pow_right_strictMono₀ (by norm_num)
  obtain ⟨hc, hcInv⟩ := hN j (hMonotone.le_iff_le.mp hLower)
  have hNorm : normAmp y ≤ 9 * R := by
    simpa only [y, xNorm_zero_eq_normAmp] using hAmp t ht
  have hEnergy : e₀ y ≤ 81 * R^2 :=
    (pow_le_pow_left₀ (show 0 ≤ normAmp y by unfold normAmp; positivity) hNorm 2).trans_eq (by ring)
  have hrTop : r j ≤ 162 * R^3 := by
    calc
      _ ≤ 2 * (R * e₀ y) := by linarith only [((s.support j).2.1 hj).1]
      _ ≤ 2 * (R * (81 * R^2)) := by gcongr
      _ = _ := by ring
  have hLTop : L⁻¹ ≤ 162 * R^2 := hLInv.trans (by linarith only [hEnergy])
  have hInv : ((R ^ (q+3))⁻¹)^2 ≤ (R^3)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg hR₀.le _))
      (inv_anti₀ (pow_pos hR₀ _) (pow_right_mono₀ hR₁ (by omega))) 2
  have hSmall : (162 * 162 : ℝ) / units.hbar ≤ R := (le_max_right _ _).trans hR
  let w := (((R ^ (q+3))⁻¹)^2 / units.hbar) / L
  have hRatio : 0 ≤ (R ^ (q+3))⁻¹ ^ 2 / units.hbar :=
    div_nonneg (sq_nonneg _) units.quantum.le
  have hw : 0 ≤ w := div_nonneg hRatio hL.le
  have hProduct : w * (c j)⁻¹ ≤ 1 := by
    calc
      _ ≤ (((R^3)⁻¹^2 / units.hbar) * (162 * R^2)) * (162 * R^3) := by
        dsimp only [w]
        rw [div_eq_mul_inv _ L]
        exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hInv units.quantum.le)
          hLTop (inv_nonneg.mpr hL.le) (div_nonneg (sq_nonneg _) units.quantum.le))
          (hcInv.trans hrTop) (inv_nonneg.mpr hc.le)
          (mul_nonneg (div_nonneg (sq_nonneg _) units.quantum.le) (by positivity))
      _ = ((162 * 162 : ℝ) / units.hbar) / R := by field_simp
      _ ≤ 1 := (div_le_iff₀ hR₀).2 (by simpa only [one_mul] using hSmall)
  change w ≤ c j
  rw [← div_eq_mul_inv] at hProduct
  exact (div_le_iff₀ hc).mp hProduct |>.trans_eq (one_mul _)

end QG.Scalar.Fields
