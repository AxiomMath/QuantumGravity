import QG.Scalar.Fields.Newton.Spin.NewtonSpinScale

/-! Complex linearity and continuity in the scaled spin coefficient. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson
open private spin_series_sum from QG.Scalar.Fields.Newton.Spin.NewtonSpinSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} (S : Sectors H) {h u : ℝ} (hu : 0 < u) (hh : 0 < h)
  {V : Set Space3} (hV : MeasurableSet V) {l k : ℕ}

local notation "J" => S.jointEnergy h 1
local notation "E" => S.jointEnergy (u*h) 1
local notation "U" => S.scaling u
local notation "A" => newtonSpinScaled S hu hh hV
local notation "Z" => newtonSpinSeries S h (mul_pos hu hh) hV

theorem high_spin_scaled_add (B C : NewtonSpin k →L[ℂ] NewtonSpin l) :
    A (B+C) = A B + A C := by
  apply LinearMap.ext
  intro v
  let w := newtonSpinScale S hu v
  have hB := newtonSpinSeries_hasSum S h (mul_pos hu hh) hV B w
  have hC := newtonSpinSeries_hasSum S h (mul_pos hu hh) hV C w
  have hSum : Z (B+C) w = Z B w + Z C w :=
    (newtonSpinSeries_hasSum S h (mul_pos hu hh) hV (B+C) w).unique
      ((hB.add hC).congr_fun fun z => by
        simp only [newtonSpinBlock, ContinuousLinearMap.add_compLpL,
          ContinuousLinearMap.comp_apply, add_apply, map_add])
  change (U).symm (Z (B+C) w) = (U).symm (Z B w) + (U).symm (Z C w)
  rw [hSum, map_add]

theorem high_spin_scaled_smul (a : ℂ) (B : NewtonSpin k →L[ℂ] NewtonSpin l) :
    A (a • B) = a • A B := by
  apply LinearMap.ext
  intro v
  let w := newtonSpinScale S hu v
  have hB := newtonSpinSeries_hasSum S h (mul_pos hu hh) hV B w
  have hSum : Z (a • B) w = a • Z B w :=
    (newtonSpinSeries_hasSum S h (mul_pos hu hh) hV (a • B) w).unique
      ((hB.const_smul a).congr_fun fun z => by
        simp only [newtonSpinBlock, ContinuousLinearMap.smul_compLpL,
          ContinuousLinearMap.comp_apply, smul_apply, map_smul])
  change (U).symm (Z (a • B) w) = a • (U).symm (Z B w)
  rw [hSum, map_smul]

theorem high_spin_scaled_sub (B C : NewtonSpin k →L[ℂ] NewtonSpin l) :
    A (B-C) = A B - A C := by
  rw [sub_eq_add_neg B C, high_spin_scaled_add, ← neg_one_smul ℂ C,
    high_spin_scaled_smul, neg_one_smul, sub_eq_add_neg]

/-- At a fixed joint-core input the series bound controls coefficient
evaluation in operator norm. -/
theorem high_spin_scaled_continuous (B : ℝ → NewtonSpin k →L[ℂ] NewtonSpin l)
    (hB : Continuous B) (v : movingEnergyCore J) :
    Continuous (fun t => A (B t) v) := by
  let w := newtonSpinScale S hu v
  let L : (NewtonSpin k →L[ℂ] NewtonSpin l) →ₗ[ℂ] H.E := {
    toFun b := A b v
    map_add' b b' := congrArg (fun T => T v) (high_spin_scaled_add S hu hh hV b b')
    map_smul' a b := congrArg (fun T => T v) (high_spin_scaled_smul S hu hh hV a b) }
  let M := (1+(l:ℝ))^l * ‖movingCorePower E (l+k) w‖
  have hBound (b : NewtonSpin k →L[ℂ] NewtonSpin l) : ‖L b‖ ≤ M*‖b‖ := by
    change ‖(U).symm (Z b w)‖ ≤ M*‖b‖
    rw [(U).symm.norm_map, mul_comm M]
    dsimp only [M]
    rw [← mul_assoc]
    exact (spin_series_sum S h (mul_pos hu hh) hV b w).2
  exact (L.mkContinuous M hBound).continuous.comp hB

end QG.Scalar.Fields
