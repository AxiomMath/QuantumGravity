import QG.Scalar.Measurements.Stations.AngularModes.StationAngularPeriod
import Mathlib.Data.Fintype.BigOperators

/-! Exact squared mass of angular synthesis on a full period rectangle. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

/-- A finite real synthesis of phase-shifted reciprocal lattice modes. -/
def stationAngularPacket (h p : ℝ) (m : ι → ℕ × ℕ) (φ a : ι → ℝ) (x y : ℝ) :=
  ∑ i, a i * stationAngularPhase h p (m i) (φ i) x y

/-- Squared Lebesgue mass on a full period rectangle equals its half-area times
the squared coefficient norm. -/
theorem stationAngularPacket_mass {h p : ℝ} (hh : 0 < h) (hp : 0 < p)
    {m : ι → ℕ × ℕ} (hm : Function.Injective m) (hm' : ∀ i, 0 < (m i).2)
    (φ a : ι → ℝ) (u v : ℝ) :
    (∫ x in u..(u+2*Real.pi/h), ∫ y in v..(v+2*Real.pi/p),
      (stationAngularPacket h p m φ a x y)^2) =
        2*Real.pi^2/(h*p) * ∑ i, (a i)^2 := by
  classical
  let f (k : ι × ι) (x y : ℝ) :=
    (a k.1 * a k.2) *
      (stationAngularPhase h p (m k.1) (φ k.1) x y *
        stationAngularPhase h p (m k.2) (φ k.2) x y)
  have hExpand (x y : ℝ) :
      (stationAngularPacket h p m φ a x y)^2 = ∑ k, f k x y := by
    rw [stationAngularPacket, pow_two, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    ring
  have hContinuous (k : ι × ι) : Continuous (Function.uncurry (f k)) := by
    dsimp [f, Function.uncurry, stationAngularPhase]
    fun_prop
  have hSection (k : ι × ι) (x : ℝ) : Continuous (f k x) := by
    dsimp [f, stationAngularPhase]
    fun_prop
  have hInnerContinuous (k : ι × ι) :
      Continuous (fun x => ∫ y in v..(v+2*Real.pi/p), f k x y) := by
    have hv : v ≤ v+2*Real.pi/p :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hp.le)
    simp only [intervalIntegral.integral_of_le hv, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) (f := f k)
      (s := Set.Icc v (v+2*Real.pi/p)) (hContinuous k) isCompact_Icc
  have hInner (x : ℝ) :
      (∫ y in v..(v+2*Real.pi/p), (stationAngularPacket h p m φ a x y)^2) =
        ∑ k : ι × ι, ∫ y in v..(v+2*Real.pi/p), f k x y := by
    simp_rw [hExpand]
    exact intervalIntegral.integral_finsetSum
      (fun k _ => (hSection k x).intervalIntegrable v _)
  have hTerm (i j : ι) :
      (∫ x in u..(u+2*Real.pi/h), ∫ y in v..(v+2*Real.pi/p), f (i, j) x y) =
        if i = j then 2*Real.pi^2/(h*p) * (a i)^2 else 0 := by
    dsimp only [f]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [stationAngularPeriod hh hp (m i) (m j) (hm' i) (hm' j) (φ i) (φ j) u v]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, sub_self, Real.cos_zero, mul_one]
      ring
    · rw [ite_eq_right (fun h => hij (hm h)), ite_eq_right hij, mul_zero]
  simp_rw [hInner]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hInnerContinuous k).intervalIntegrable u _),
    Fintype.sum_prod_type]
  simp_rw [hTerm]
  simp [Finset.mul_sum]


end QG.Scalar.Measurements.Stations
