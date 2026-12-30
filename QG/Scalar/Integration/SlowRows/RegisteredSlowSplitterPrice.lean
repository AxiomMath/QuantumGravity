import QG.Scalar.Integration.SlowRows.RegisteredSlowSplitter
import QG.Boson.DyadicBound
import QG.Scalar.Integration.Operations.DyadicClockMesh

/-! The radial plane integral supplies the second inverse square root. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields.OccupiedSandwich
open private cubicMixedSplitter from QG.Scalar.Fields.Occupation.OccupiedMixedRow
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- A pointwise annular plane bound gives a splitter norm uniform in the
absolute cut, number of spectators, and spin entry. -/
theorem slow_splitter_price (C : ℝ) (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (c : Constants) (cut : ShearCut) (k m : ℕ) (a : Spins 3),
      (∀ q : Space3 × Space3, ‖cubicLabMixed c cut k (cubicMixedPlane q) a‖ ≤
        (C * (1 + Real.log (r k)) / Real.sqrt (r k)) * shellMajorant k q.1) →
      ‖cubicMixedSplitter c cut k m a‖ ≤ C' * (1 + Real.log (r k)) / r k := by
  let A := ∫ q, shellMajorant 0 q ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  refine ⟨C * Real.sqrt A, mul_nonneg hC (Real.sqrt_nonneg _), ?_⟩
  intro c cut k m a hBound
  let D := C * (1 + Real.log (r k)) / Real.sqrt (r k)
  have hr := radialDyad_pos k
  have hlog := Real.log_nonneg (radialDyad_one_le k)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hM : MemLp (fun q => D * shellMajorant k q) 2 volume :=
    (shellMajorant_mem k).const_mul D
  have hNorm (q : Space3) : ‖D * shellMajorant k q‖ = D * shellMajorant k q :=
    Real.norm_of_nonneg (mul_nonneg hD (shellMajorant_nonneg k q))
  have hSplitter := slow_splitter_norm_of_majorant c cut k m a hM (fun q => by
    rw [hNorm]
    exact hBound q)
  refine hSplitter.trans_eq ?_
  calc
    Real.sqrt (∫ q, ‖D * shellMajorant k q‖ ^ 2) = Real.sqrt (D ^ 2 * (A / r k)) := by
      simp_rw [hNorm, mul_pow, integral_const_mul]
      rw [shellMajorant_sq k]
      rfl
    _ = D * (Real.sqrt A / Real.sqrt (r k)) := by
      rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD, Real.sqrt_div hA]
    _ = (C * Real.sqrt A) * (1 + Real.log (r k)) / r k := by
      dsimp only [D]
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hr.le]
      ring

end QG.Scalar.Integration.RegisteredSplitting
