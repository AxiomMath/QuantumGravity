import QG.Scalar.Scattering.PairComparison.PairShiftBlock
import QG.Scalar.Scattering.PairComparison.PairShiftProject
import QG.Scalar.Scattering.Shifts.HardShiftReverseHilbert

/-! Section domains and the gated price after selecting the two-scalar input. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift

open private volume_ac_hardShiftSector from QG.Scalar.Scattering.Shifts.HardShiftReverseHilbert
open private hardShift_cartesian_congr hardShift_symmetricSector_congr
  from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private lowerClock_shiftGated_integral from QG.Scalar.Scattering.Shifts.HardShiftGatedPairing
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private gatedShiftPrice gatedShiftPrice_nonneg
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator

variable {c : Constants}

/-- Keep only the two-scalar polarization of an active incoming wave. -/
def pairShiftScalar (u : Sector 2) : Sector 2 :=
  fun q s => if allScalar s then u q s else 0

private theorem pairShiftScalar_spectator (x : Realized c) {n : ℕ} (b : Spins n) (u : x.H.E) :
    ∀ᵐ k : Shell n ∂volume,
      spectator (r := 2) x (pairShiftProject x b u) k b =ᵐ[volume]
        pairShiftScalar (spectator x u k b) := by
  filter_upwards [pairShiftProject_spectator x b u] with k hk
  exact (volume_ac_hardShiftSector 2).ae_le hk

private theorem pairShiftScalar_entry (x : Realized c) {B : ℝ} (d : Data c B) {n : ℕ}
    (b : Spins n) (u v : x.H.E) :
    (fun k : Shell n => LowerClock.shiftPair d (spectator x (pairShiftProject x b u) k b)
      (spectator x v k b)) =ᵐ[volume]
      fun k => LowerClock.shiftPair d (pairShiftScalar (spectator x u k b)) (spectator x v k b) := by
  filter_upwards [pairShiftScalar_spectator x b u] with k hk
  exact lowerClock_shiftPair_congr d hk EventuallyEq.rfl

/-- The projected block is the lift of the scalar-restricted active pairing. -/
theorem pairShiftBlock_scalar (x : Realized c) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    (n : ℕ) (u v : x.H.E) :
    let P := LowerClock.cut x B (n+3)
    let d := hardShiftData c hB hb
    let f := fun a b => LowerClock.shiftPair d (pairShiftScalar a) b
    RadialForms.Sections x f
        (fun a b => HardShift.Domain d (pairShiftScalar a) ∧ SymmetricSector (cartesian c b))
        n (P u) (P v) ∧
      pairShiftBlock hB hb (fun _ b => pairShiftProject x b) n u v =
        RadialForms.lifted x f n (P u) (P v) := by
  intro P d f
  constructor
  · intro b
    refine ⟨?_, ?_⟩
    · filter_upwards [pairShiftScalar_spectator x b (P u),
        lowerClock_shiftDomain hB hb n (pairShiftProject x b (P u)) (P v) b] with k hk hdom
      exact ⟨hardShiftData_domain c hB hb
        (hardShift_symmetricSector_congr (hardShift_cartesian_congr c hk) hdom.1.1), hdom.2⟩
    · have hi := (lowerClock_shiftGated_integral hB hb (n+3) n (pairShiftProject x b u) v b).1
      rw [← pairShiftProject_cut x b B (n+3) u] at hi
      exact hi.congr (pairShiftScalar_entry x d b (P u) (P v))
  · have hsum :
        (∑ b : Spins n, ∫ k, LowerClock.shiftPair d
          (spectator x (pairShiftProject x b (P u)) k b) (spectator x (P v) k b)) =
        ∑ b : Spins n, ∫ k, f (spectator x (P u) k b) (spectator x (P v) k b) :=
      Finset.sum_congr rfl fun b _ => integral_congr_ae (pairShiftScalar_entry x d b (P u) (P v))
    exact congrArg (fun z : ℂ => (RadialForms.coefficient 2 3 n : ℂ) * z) hsum

theorem pairShiftBlock_bound (x : Realized c) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    (n : ℕ) (u v : x.H.E) :
    ‖pairShiftBlock hB hb (fun _ b => pairShiftProject x b) n u v‖ ≤
      gatedShiftPrice c B n * ‖u‖ * ‖v‖ := by
  let P := LowerClock.cut x B (n+3)
  let d := hardShiftData c hB hb
  let C := Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ) *
    Real.sqrt (hardShiftSectionPrice c (gateActiveCap c B n)).toReal
  have hcut (w : x.H.E) : ‖P w‖ ≤ ‖w‖ := by
    dsimp only [P]
    rw [LowerClock.cut_apply_eq_gate]
    exact (lowerClock_gate_contract B _).trans
      ((Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic _)
  have hterm (b : Spins n) :
      ‖∫ k, LowerClock.shiftPair d (spectator x (pairShiftProject x b (P u)) k b)
        (spectator x (P v) k b)‖ ≤ C * ‖u‖ * ‖v‖ := by
    have hi := (lowerClock_shiftGated_integral hB hb (n+3) n (pairShiftProject x b u) v b).2
    rw [← pairShiftProject_cut x b B (n+3) u] at hi
    have hproject : ‖pairShiftProject x b (P u)‖ ≤ ‖P u‖ := by
      simpa only [one_mul] using
        (pairShiftProject x b).le_of_opNorm_le
          (IsStarProjection.norm_le _ (pairShiftProject_star x b)) (P u)
    refine hi.trans ?_
    change C * ‖pairShiftProject x b (P u)‖ * ‖P v‖ ≤ C * ‖u‖ * ‖v‖
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hproject.trans (hcut u)) hC)
      (hcut v) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
  have hcoef : 0 ≤ RadialForms.coefficient 2 3 n := by unfold RadialForms.coefficient; positivity
  unfold pairShiftBlock
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef]
  calc
    _ ≤ RadialForms.coefficient 2 3 n * ∑ b : Spins n,
        ‖∫ k, LowerClock.shiftPair d (spectator x (pairShiftProject x b (P u)) k b)
          (spectator x (P v) k b)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hcoef
    _ ≤ RadialForms.coefficient 2 3 n * ∑ _ : Spins n, C * ‖u‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hterm b) hcoef
    _ = RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) * C * ‖u‖ * ‖v‖ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hcard : (1 : ℝ) ≤ Fintype.card (Spins 3) := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Spins 3))
      have hprice : (hardShiftSectionPrice c (gateActiveCap c B n)).toReal ≤
          hardShiftCartesianPrice c (gateActiveCap c B n) := by
        unfold hardShiftCartesianPrice
        exact le_mul_of_one_le_left ENNReal.toReal_nonneg hcard
      have hfactor : C ≤ Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ) *
          Real.sqrt (hardShiftCartesianPrice c (gateActiveCap c B n)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprice) (by positivity)
      unfold gatedShiftPrice
      calc
        _ ≤ RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
            (Real.sqrt 3 * (Fintype.card (Spins 3) : ℝ) *
              Real.sqrt (hardShiftCartesianPrice c (gateActiveCap c B n))) * ‖u‖ * ‖v‖ := by
          gcongr
        _ = _ := by ring

end QG.Scalar.Scattering
