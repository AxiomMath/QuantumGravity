import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedTower
import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedAction
import QG.Scalar.Integration.Splitting.RegisteredCountTransport
import QG.Scalar.Integration.SlowRows.RegisteredSlowTail
import QG.Scalar.Fields.Occupation.OccupiedMixedMotion

/-! On a total-count input through d, both signs of the compressed
mixed shell are read at ceiling d+1. The output has no discarded tail. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich Scattering
open Scattering.RadialRegistration (base)
open private slowRaiseCap from QG.Scalar.Integration.SlowRows.RegisteredSlowRaise
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- Strong exhaustion on the left removes a stable total count cut.
Only an individual right prefix is required to stabilize. -/
theorem slow_prefix_of_compressions {H : Hilbert} (E : Spectrum H)
    (K : Op H) (T : ℕ → Op H)
    (hK : ∀ n : ℕ, E.P (Iic (n : ℝ)) * K * E.P (Iic (n : ℝ)) = T n)
    (d b : ℕ) (hb : d ≤ b)
    (hStable : ∀ n ≥ b, T n * E.P (Iic (d : ℝ)) = T b * E.P (Iic (d : ℝ))) :
    K * E.P (Iic (d : ℝ)) = T b * E.P (Iic (d : ℝ)) := by
  let P (n : ℕ) := E.P (Iic (n : ℝ))
  apply ContinuousLinearMap.ext
  intro v
  refine tendsto_nhds_unique (spectrum_Iic_tendsto E (K (P d v))) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  have hPD : P n * P d = P d := by
    unfold P
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_right.mpr (Iic_subset_Iic.mpr (Nat.cast_le.mpr (hb.trans hn)))]
  have he : T b * P d = P n * K * P d := by
    rw [← hStable n hn, ← hK n, mul_assoc (P n * K), hPD]
  exact DFunLike.congr_fun he v

variable (c : Constants) (cut : ShearCut) (lo hi : ℝ) (k : ℕ)

theorem slow_mixed_right (K : Op completedHilbert) :
    let P : ℕ → Op completedHilbert := fun n => (base c).F.number.P (Iic (n : ℝ))
    let Q := (slowAnnularCount c lo hi k).P (Iic (slowRaiseCap k))
    let R : ℕ → Op completedHilbert := canonicalCubicMixedRow (base c).F c cut k
    (∀ n, P n * K * P n = Q * R n * Q) →
    ∀ d, K * P d = Q * R (d+1) * Q * P d := by
  intro P Q R hK d
  refine slow_prefix_of_compressions (base c).F.number K (fun n => Q * R n * Q) hK d (d+1)
    (Nat.le_succ d) ?_
  intro n hn
  have hComm : Q * P d = P d * Q := (slow_annular_number c lo hi k measurableSet_Iic d).eq
  have hStable : R n * P d = R (d+1) * P d := by
    simp only [R, canonicalCubicMixedRow, add_mul]
    exact congrArg₂ (· + ·) (slow_mixed_raise_stable c cut k hn)
      (slow_mixed_raise_adjoint_stable c cut k hn)
  change Q * R n * Q * P d = Q * R (d+1) * Q * P d
  rw [mul_assoc (Q * R n), mul_assoc (Q * R (d+1)), hComm, mul_assoc Q, mul_assoc Q,
    ← mul_assoc (R n), hStable, mul_assoc]

/-- Signed motion and the split field action need only the finite
laboratory rows. The two annular cuts preserve the appropriate family
on each side of the row. -/
theorem slow_mixed_laws (K : Op completedHilbert) :
    let P : ℕ → Op completedHilbert := fun n => (base c).F.number.P (Iic (n : ℝ))
    let Q := (slowAnnularCount c lo hi k).P (Iic (slowRaiseCap k))
    let R : ℕ → Op completedHilbert := canonicalCubicMixedRow (base c).F c cut k
    (∀ d, K * P d = Q * R (d+1) * Q * P d) →
    (∀ M : RadialMotion, Function.Commute (Complex.I • K : Op completedHilbert) (M.act (base c))) ∧
    ∀ d out, FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) (K * P d) := by
  intro P Q R hRead
  constructor
  · intro M
    refine count_extension_motion (c := c) (F := fun d => Q * R (d+1) * Q) ?_ M ?_
    · intro d v hv
      have h := DFunLike.congr_fun (hRead d) v
      change K (P d v) = (Q * R (d+1) * Q) (P d v) at h
      rw [show P d v = v from hv] at h
      exact h
    · intro d
      have hQ : Function.Commute Q (M.act (base c)) :=
        slow_annular_motion c lo hi k measurableSet_Iic M
      rw [← smul_mul_assoc, ← mul_smul_comm]
      exact (hQ.comp_left (canonicalCubicMixedRow_motion (base c) M cut k (d+1))).comp_left hQ
  · intro d out
    rw [hRead]
    exact (((slow_annular_group c lo hi k measurableSet_Iic out).comp
      (slow_mixed_row_action c out cut k (d+1))).comp
        (slow_annular_field c lo hi k measurableSet_Iic out)).comp
          (fieldFamilies_number (base c) d out)

end QG.Scalar.Integration.RegisteredSplitting
