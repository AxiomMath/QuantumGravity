import QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryRows
import QG.Scalar.Scattering.LateTime.Groups.LateLift

/-! Recover the ordinary band slots at the actual lower-clock cutoff. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private ordinaryActiveArityFactor from QG.Scalar.Scattering.LowerClock.LowerClockOrdinaryRows
open private lowerClock_cutKernel lowerClock_slotBound_compensated
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private LowerClockSlotBound lowerClock_slotBound_of_absolute
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

/-- The balanced ordinary marginal price bounds the spin-summed slot
price of the ordinary band at the same physical gate. -/
theorem late_ordinary_lift {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {a b : ℕ} {B Y : ℝ} (d : ActiveBands.Data) (n : ℕ)
    (hd : 5 ≤ 2+a+(2+b)) (h : LateOrdinaryPrice p A a b (gateActiveCap c B n) Y) :
    ∃ H : LateLift p (ActiveBands.block d A c 0 (2+a) (2+b)) B n,
      (Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b)) * H.price ≤ Y := by
  obtain ⟨Q, hQ, hY, hrow⟩ := h
  let D := gateActiveCap c B n
  let L := ENNReal.ofReal Q * occupationRestMeasure b univ
  let R := ENNReal.ofReal Q * occupationRestMeasure a univ
  let C := Real.sqrt L.toReal * Real.sqrt R.toReal
  let K := activeEnergyCut D (fun _ _ => ordinaryBlock A c) (2+a) (2+b)
  have he : lowerClock_cutKernel D (ActiveBands.block d A c 0 (2+a) (2+b)) = K := by
    funext u v i j
    simp only [K, lowerClock_cutKernel, ActiveBands.block, ActiveBands.ordinary, ite_eq_left hd,
      activeEnergyCut]
  have hslot (i : Spins (2+a)) (j : Spins (2+b)) :
      LowerClockSlotBound p (lowerClock_cutKernel D (ActiveBands.block d A c 0 (2+a) (2+b)))
        n i j C := by
    rw [he]
    have hK : Measurable (fun z : Shell (2+a) × Shell (2+b) => K z.1 z.2 i j) := by
      have hE : MeasurableSet {z : Shell (2+a) × Shell (2+b) | (total z.1).1 ≤ D} := by
        unfold total nullVec
        exact measurableSet_le (by fun_prop) measurable_const
      exact Measurable.ite hE (measurable_ordinaryBlock A c i j) measurable_const
    exact lowerClock_slotBound_of_absolute p K n i j
      (lowerClock_slotBound_compensated p K i j hK (ordinaryMassBalance a b)
        (measurable_ordinaryMassBalance a b) (positive_ordinaryMassBalance a b)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (hrow i j))
  refine ⟨⟨C, mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hslot⟩, ?_⟩
  change (Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b)) * C ≤ Y
  dsimp only [C,L,R]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hQ,
    Real.sqrt_mul hQ, Real.sqrt_mul hQ]
  calc
    _ = ordinaryActiveArityFactor a b * (Real.sqrt Q * Real.sqrt Q) := by
      unfold ordinaryActiveArityFactor
      ring
    _ ≤ Y := by rwa [Real.mul_self_sqrt hQ]

end QG.Scalar.Scattering
