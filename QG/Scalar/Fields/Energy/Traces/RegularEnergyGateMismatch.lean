import QG.Scalar.Fields.Energy.Traces.RegularEnergyGatePreparation

/-! The projected order-zero mismatch on the full fitted energy gate. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule activation e₀ r units)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 900000

/-- The literal difference of the two projected native paths costs
`2 / band` in order-zero energy, uniformly in every translation.
The positive native factor is `sqrt (R / r j)` and the bandwidth is
eventually at most `sqrt (r j)`. Their product cancels the dyadic
radius in the first rapid power. -/
theorem regularEnergyGate_projected_mismatch_two_paths {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (s : Schedule) :
    ∃ start : ℕ, ∀ (F : FittedPath s a) (i : Bool), ∀ᶠ R in atTop,
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j ≥ start,
      ∀ (S : Stage s j), S.project = nativeRadialPhysicalProject s j →
        ∀ (f : Bool) (x : Space3),
          let z := native R j (regularHeatScheduledPath (referencePath a) F.z f i R t)
          let w := native R j (referencePath a i t)
          let e := toEnergy units (S.project (DS.translate x z) - S.project (DS.translate x w))
          Amplitude z ∧ X 0 e ∧ xNorm 0 e ≤ 2 / s.band j := by
  have hBandPos j := (s.slow s.band (by simp)).2.2 j
  have hSlow := (s.slow s.band (by simp)).2.1 (1 / 2) (by norm_num)
  obtain ⟨start, hStart⟩ := eventually_atTop.mp hSlow
  refine ⟨start, fun F i => ?_⟩
  filter_upwards [fittedPath_native_projected_energy_error_of_pos F i 0 1,
    F.follows i, eventually_ge_atTop (1 : ℝ)] with R hFit hFollows hR t ht j hj S hProj f x z w e
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hj₀ : 0 < r j := by unfold r; positivity
  have hAmp : Amplitude (toAmp units (regularHeatScheduledPath (referencePath a) F.z f i R t)) := by
    cases f
    · exact ((a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)).2.2.1
    · exact (hFollows t ht).2.1
  refine ⟨NativePlaneLocality.amplitude_native hR₀ j hAmp, ?_⟩
  cases f
  · have hSame : z = w := rfl
    have hZero : e = 0 := by
      dsimp only [e]
      rw [hSame, sub_self]
      funext ξ
      simp [toEnergy, weightedAmp]
    rw [hZero, xNorm_zero]
    exact ⟨x_zero 0, div_nonneg (by norm_num) (hBandPos j).le⟩
  · have hSmall : s.band j ≤ Real.sqrt (r j) := by
      have h := hStart j hj
      rw [abs_of_nonneg (hBandPos j).le] at h
      simpa only [Real.sqrt_eq_rpow, zero_add] using h
    have hMul : Real.sqrt (R / r j) * s.band j ≤ R := calc
      _ ≤ Real.sqrt (R / r j) * Real.sqrt (r j) :=
        mul_le_mul_of_nonneg_left hSmall (Real.sqrt_nonneg _)
      _ = Real.sqrt R := by
        rw [Real.sqrt_div hR₀.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hj₀).ne']
      _ ≤ R := by
        have hSq : R ≤ R ^ 2 := le_self_pow₀ hR (by decide)
        simpa only [Real.sqrt_sq hR₀.le] using Real.sqrt_le_sqrt hSq
    have hCost : 2 * Real.sqrt (R / r j) * R⁻¹ ≤ 2 / s.band j := by
      apply (le_div_iff₀ (hBandPos j)).2
      calc
        _ = 2 * ((Real.sqrt (R / r j) * s.band j) * R⁻¹) := by ring
        _ ≤ 2 * (R * R⁻¹) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hMul (inv_nonneg.mpr hR₀.le)) (by norm_num)
        _ = 2 := by rw [mul_inv_cancel₀ hR₀.ne', mul_one]
    obtain ⟨hX, hNorm⟩ := hFit t ht j x
    have hEq : e = toEnergy units
        (nativeRadialPhysicalProject s j (DS.translate x (native R j (F.z i R t))) -
          nativeRadialPhysicalProject s j (DS.translate x (native R j (referencePath a i t)))) := by
      change toEnergy units
        (S.project (DS.translate x (native R j (F.z i R t))) -
          S.project (DS.translate x (native R j (referencePath a i t)))) = _
      rw [hProj]
    rw [hEq]
    refine ⟨hX, ?_⟩
    exact hNorm.trans (by simpa only [pow_zero, mul_one, pow_one] using hCost)

end QG.Scalar.Fields
