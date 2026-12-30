import QG.Scalar.Integration.SlowRows.RegisteredSlowSymbol
import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedCounts
import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedForm

/-! The one-to-two term at arbitrary total count, sharp only in the active annular
occupation. `sp:I:obs:slow-comm`. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich Scattering
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (legEnergy)
open Canonical.CellRegion (legEnergy_measurable)
open private cubicMixedSplitter from QG.Scalar.Fields.Occupation.OccupiedMixedRow
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem slow_column_sum {H : Hilbert} {h : ℝ} (F : Fock H h)
    (s : Finset ℕ) (d : ℕ) (u : H.E) :
    Real.sqrt (∑ m ∈ s, ‖hardFockColumn F (d+m) u‖ ^ 2) ≤ ‖u‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _, ?_⟩
  have hi := fock_sector_diagonal_hasSum F u
  rw [← hi.tsum_eq]
  simp only [hardFockColumn_norm_sq]
  have hinj : Function.Injective (fun m : ℕ => d+m) := fun _ _ h => Nat.add_left_cancel h
  have hsum := hi.summable.sum_le_tsum (s.image (d+·)) (fun _ _ => sectorInner_diag_nonneg _)
  rw [Finset.sum_image hinj.injOn] at hsum
  exact hsum

private theorem slow_mixed_rate (k M : ℕ) :
    ((M : ℝ)+1) * Real.sqrt M ≤ (M : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * M := by
  have hm : Real.sqrt M ≤ (M : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) M
  have hpow : (M : ℝ) ^ (3/2 : ℝ) = M * Real.sqrt M := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add_of_nonneg
      (Nat.cast_nonneg M) (by norm_num) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  rw [add_mul, one_mul, hpow]
  exact add_le_add le_rfl (hm.trans (le_mul_of_one_le_left (Nat.cast_nonneg M)
    (Real.one_le_rpow (radialDyad_one_le k) (by norm_num))))

variable (c : Constants) (cut : ShearCut) {lo hi : ℝ}
    (hlo : lo ≤ c.hbar / (2 * c.mass)) (hhi : 2 * c.hbar / c.mass ≤ hi)
    {k : ℕ} (hr : 2 ≤ r k)

include hlo hhi hr

/-- The full upward row has exactly one more leg in the annulus. -/
theorem slow_mixed_raise_shift (n M : ℕ) :
    let N := slowAnnularCount c lo hi k
    let R : Op completedHilbert := cubicMixedRaise (base c).F c cut k n
    N.P {((M+1 : ℕ) : ℝ)} * R = R * N.P {(M : ℝ)} := by
  intro N R
  let ha := legEnergy_measurable c
    (measurableSet_Icc (a := lo / (r k * Real.sqrt (Real.log (r k)))) (b := hi / r k))
  simp only [R, cubicMixedRaise, Finset.mul_sum, Finset.sum_mul, Nat.cast_add, Nat.cast_one]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
    slow_mixed_count_shift c cut k m a ha (slow_mixed_support c cut hlo hhi hr a) M

/-- Uniformity in the total ceiling permits removal of that ceiling
before the two annular projections in the final mixed row. -/
theorem slow_mixed_raise_norm {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ m a, ‖cubicMixedSplitter c cut k m a‖ ≤ C * (1 + Real.log (r k)) / r k)
    (n M : ℕ) :
    let N := slowAnnularCount c lo hi k
    let R : Op completedHilbert := cubicMixedRaise (base c).F c cut k n
    ‖R * N.P {(M : ℝ)}‖ ≤ ((Fintype.card (Spins 3) : ℝ) * C) * (1 + Real.log (r k)) ^ 1 *
      ((r k)⁻¹ * ((M : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * M)) := by
  intro N R
  let D := C * (1 + Real.log (r k)) / r k
  let K := D * ((M : ℝ)+1) * Real.sqrt M
  let A := (Fintype.card (Spins 3) : ℝ)
  let P := N.P {(M : ℝ)}
  have ha := legEnergy_measurable c
    (measurableSet_Icc (a := lo / (r k * Real.sqrt (Real.log (r k)))) (b := hi / r k))
  have hr₀ := radialDyad_pos k
  have hlog := Real.log_nonneg (radialDyad_one_le k)
  have hD : 0 ≤ D := by unfold D; positivity
  have hK₀ : 0 ≤ K := by unfold K; positivity
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hP : IsStarProjection P := ⟨(N.inter _ _ (measurableSet_singleton _)
    (measurableSet_singleton _)).symm.trans (congrArg N.P (inter_self _)), N.symm _ (measurableSet_singleton _)⟩
  refine le_trans (b := A * K) (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_) ?_
  · intro x
    let v := P x
    let u := R v
    have hv : P v = v := DFunLike.congr_fun hP.1 x
    have hu : N.P {((M+1 : ℕ) : ℝ)} u = u := by
      change (N.P _ * R) v = R v
      rw [slow_mixed_raise_shift c cut hlo hhi hr n M, mul_apply_eq_comp]
      exact congrArg R hv
    let L (m : ℕ) := ‖hardFockColumn (base c).F (2+m) u‖
    let B (m : ℕ) := ‖hardFockColumn (base c).F (1+m) v‖
    let s := Finset.range (n-1)
    have hsum : ∑ m ∈ s, L m * B m ≤ ‖u‖ * ‖v‖ :=
      (Real.sum_mul_le_sqrt_mul_sqrt s L B).trans
        (mul_le_mul (slow_column_sum (base c).F s 2 u) (slow_column_sum (base c).F s 1 v)
          (Real.sqrt_nonneg _) (norm_nonneg _))
    have hterm (m : ℕ) (a : Spins 3) :
        ‖⟪u, cubicMixedSpinBlock (base c).F c cut k m a v⟫_ℂ‖ ≤ K * (L m * B m) := by
      refine (slow_mixed_form c ha cut k m M a (slow_mixed_support c cut hlo hhi hr a) u v hu hv).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hK m a) (by positivity)) (Real.sqrt_nonneg _)) (by positivity)
    have hbound : ‖u‖ * ‖u‖ ≤ (A * K * ‖x‖) * ‖u‖ := by
      calc
        _ = ‖⟪u, R v⟫_ℂ‖ := by
          change _ = ‖⟪u, u⟫_ℂ‖
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
            ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two]
        _ ≤ ∑ m ∈ s, ∑ _a : Spins 3, K * (L m * B m) := by
          simp only [R, cubicMixedRaise, sum_apply, inner_sum]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hterm m a))
        _ = A * K * ∑ m ∈ s, L m * B m := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, A, mul_assoc]
        _ ≤ A * K * (‖u‖ * ‖x‖) := mul_le_mul_of_nonneg_left
          (hsum.trans (mul_le_mul_of_nonneg_left ((P.le_opNorm x).trans
            (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)) (norm_nonneg _))) (by positivity)
        _ = _ := by ring
    change ‖u‖ ≤ A * K * ‖x‖
    rcases (norm_nonneg u).eq_or_lt with hz | hp
    · rw [← hz]
      positivity
    exact le_of_mul_le_mul_right hbound hp
  · unfold K
    rw [mul_assoc D]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (slow_mixed_rate k M) hD) hA).trans_eq ?_
    unfold A D
    ring

end QG.Scalar.Integration.RegisteredSplitting
