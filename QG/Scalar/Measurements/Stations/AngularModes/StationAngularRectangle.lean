import QG.Scalar.Measurements.Stations.AngularModes.StationAngularPacket

/-! Squared angular packet mass on centered open rectangles. -/

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

/-- The mass on the centered one-period rectangle is half its area times the
sum of squared coefficients. -/
theorem stationAngularRectangle {p : ℝ} (hp : 0 < p)
    {m : ι → ℕ × ℕ} (hm : Function.Injective m) (hm' : ∀ i, 0 < (m i).2)
    (θ a : ι → ℝ) (z φ : ℝ) :
    (∫ x in Ioo (z - Real.pi / p) (z + Real.pi / p),
      ∫ y in Ioo (φ - Real.pi / p) (φ + Real.pi / p),
        (stationAngularPacket p p m θ a x y) ^ 2) =
      2 * Real.pi ^ 2 / (p * p) * ∑ i, (a i) ^ 2 := by
  have hWidth : 0 ≤ Real.pi / p := div_nonneg Real.pi_pos.le hp.le
  have hOrder (u : ℝ) : u - Real.pi / p ≤ u + Real.pi / p := by linarith
  have hEnd (u : ℝ) : u - Real.pi / p + 2 * Real.pi / p = u + Real.pi / p := by ring
  simpa only [hEnd, intervalIntegral.integral_of_le (hOrder z),
    intervalIntegral.integral_of_le (hOrder φ), integral_Ioc_eq_integral_Ioo] using
    stationAngularPacket_mass hp hp hm hm' θ a (z - Real.pi / p) (φ - Real.pi / p)

/-- Doubling both side lengths gives four times the squared packet mass. -/
theorem stationAngularRectangle_double {p : ℝ} (hp : 0 < p)
    {m : ι → ℕ × ℕ} (hm : Function.Injective m) (hm' : ∀ i, 0 < (m i).2)
    (θ a : ι → ℝ) (z φ : ℝ) :
    (∫ x in Ioo (z - 2 * Real.pi / p) (z + 2 * Real.pi / p),
      ∫ y in Ioo (φ - 2 * Real.pi / p) (φ + 2 * Real.pi / p),
        (stationAngularPacket p p m θ a x y) ^ 2) =
      8 * Real.pi ^ 2 / (p * p) * ∑ i, (a i) ^ 2 := by
  let doubled (i : ι) : ℕ × ℕ := (2 * (m i).1, 2 * (m i).2)
  have hTwo : 0 < (2 : ℕ) := by decide
  have hInj : Function.Injective doubled := by
    intro i j hij
    exact hm (Prod.ext (Nat.eq_of_mul_eq_mul_left hTwo (congrArg Prod.fst hij))
      (Nat.eq_of_mul_eq_mul_left hTwo (congrArg Prod.snd hij)))
  have hPositive (i : ι) : 0 < (doubled i).2 := Nat.mul_pos hTwo (hm' i)
  have hPacket (x y : ℝ) :
      stationAngularPacket (p / 2) (p / 2) doubled θ a x y =
        stationAngularPacket p p m θ a x y := by
    unfold stationAngularPacket
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [stationAngularPhase, doubled, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  have hWidth : Real.pi / (p / 2) = 2 * Real.pi / p := by
    field_simp [hp.ne']
  have hMass : 2 * Real.pi ^ 2 / ((p / 2) * (p / 2)) = 8 * Real.pi ^ 2 / (p * p) := by
    field_simp [hp.ne']
    ring
  have hpHalf : 0 < p / 2 := div_pos hp two_pos
  simpa only [hPacket, hWidth, hMass] using
    stationAngularRectangle hpHalf hInj hPositive θ a z φ

end QG.Scalar.Measurements.Stations
