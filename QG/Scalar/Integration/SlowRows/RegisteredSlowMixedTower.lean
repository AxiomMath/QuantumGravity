import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedNorm
import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedStable
import QG.Scalar.Integration.SlowRows.RegisteredSlowAnnularEvents
import QG.Scalar.Integration.SlowRows.RegisteredSlowAnnularCap
import QG.Scalar.Integration.SlowRows.RegisteredSlowRaisePrice
import QG.Scalar.Fields.Newton.Profiles.NewtonColourTower

/-! First remove the total count ceiling on each fixed annular input.
The finite sum of sharp raises is precisely the two-sided annular
compression of the physical raising operator on every total cut. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Recognition Fields Fields.OccupiedSandwich Scattering
open Scattering.RadialRegistration (base)
open private cubicMixedSplitter from QG.Scalar.Fields.Occupation.OccupiedMixedRow
open private slowRaiseCap slowRaiseIndices from QG.Scalar.Integration.SlowRows.RegisteredSlowRaise
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable (c : Constants) (cut : ShearCut) {lo hi : ℝ}
    (hlo : lo ≤ c.hbar / (2 * c.mass)) (hhi : 2 * c.hbar / c.mass ≤ hi)
    {k : ℕ} (hr : 2 ≤ r k)

include hlo hhi hr

private theorem slow_mixed_tower {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ m a, ‖cubicMixedSplitter c cut k m a‖ ≤ C * (1 + Real.log (r k)) / r k)
    (M : ℕ) :
    let N := slowAnnularCount c lo hi k
    let P : ℕ → Op completedHilbert := fun n => (base c).F.number.P (Iic (n : ℝ))
    ∃ T : Op completedHilbert, N.P {((M+1 : ℕ) : ℝ)} * T * N.P {(M : ℝ)} = T ∧
      ‖T‖ ≤ ((Fintype.card (Spins 3) : ℝ) * C) * (1 + Real.log (r k)) ^ 1 *
        ((r k)⁻¹ * ((M : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * M)) ∧
      ∀ n : ℕ, P n * T * P n = (cubicMixedRaise (base c).F c cut k n : Op completedHilbert) * N.P {(M : ℝ)} := by
  intro N P
  let R (n : ℕ) : Op completedHilbert := cubicMixedRaise (base c).F c cut k n
  let L := N.P {(M : ℝ)}
  let U := N.P {((M+1 : ℕ) : ℝ)}
  let A (n : ℕ) := R n * L
  have hComp (i n : ℕ) (hin : i ≤ n) : P i * A n * P i = A i := by
    have hLP : L * P i = P i * L := (slow_annular_number c lo hi k (measurableSet_singleton _) i).eq
    have hR : P i * R n * P i = R i := slow_mixed_raise_tower c cut k hin
    rw [show A n = R n * L from rfl, mul_assoc (P i) _ (P i), mul_assoc (R n), hLP,
      ← mul_assoc (R n), ← mul_assoc, ← mul_assoc, hR]
  have hId : L * L = L :=
    (N.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _)).symm.trans
      (congrArg N.P (inter_self _))
  have hFixed (n : ℕ) : U * A n * L = A n := by
    have he : U * R n = R n * L := slow_mixed_raise_shift c cut hlo hhi hr n M
    unfold A
    rw [← mul_assoc, he, mul_assoc, hId, mul_assoc, hId]
  have hlog := Real.log_nonneg (radialDyad_one_le k)
  have hpos := radialDyad_pos k
  obtain ⟨T, hT, hNorm, hP⟩ := newton_colour_tower (base c).F.number A
    (hT := fun n => slow_mixed_raise_norm c cut hlo hhi hr hC hK n M) (by positivity) hComp
  refine ⟨T, ?_, hNorm, hP⟩
  apply ContinuousLinearMap.ext
  intro v
  exact tendsto_nhds_unique_of_forall ((U.continuous.tendsto _).comp (hT (L v))) (hT v)
    (fun n => DFunLike.congr_fun (hFixed n) v)

private theorem slow_mixed_raise_cap (n : ℕ) :
    let N := slowAnnularCount c lo hi k
    let Q := N.P (Iic (slowRaiseCap k))
    let R : Op completedHilbert := cubicMixedRaise (base c).F c cut k n
    slowRaise k 1 (fun M => R * N.P {(M : ℝ)}) = Q * R * Q := by
  intro N Q R
  let t := slowRaiseCap k
  let b := ⌊t⌋₊
  let P (i : ℕ) := N.P {(i : ℝ)}
  have ht : 0 ≤ t := by unfold t slowRaiseCap; positivity
  have hQ : Q = ∑ i ∈ Finset.range (b+1), P i := (slow_annular_cap c lo hi k ht).symm
  have hstep (i : ℕ) : Q * R * P i = Q * P (i+1) * R := by
    have he : P (i+1) * R = R * P i := slow_mixed_raise_shift c cut hlo hhi hr n i
    rw [mul_assoc Q, mul_assoc Q, he]
  have hLast : Q * P (b+1) = 0 := by
    have hEmpty : Iic t ∩ {((b+1 : ℕ) : ℝ)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨hx, rfl⟩
      exact (Nat.not_succ_le_self b) (Nat.le_floor hx)
    change N.P (Iic t) * N.P _ = 0
    rw [← N.inter _ _ measurableSet_Iic (measurableSet_singleton _), hEmpty]
    exact ContinuousLinearMap.ext fun v => (lawZero N MeasurableSet.empty v).mp measure_empty
  have hSum : slowRaiseIndices k 1 = Finset.range b := by
    simp only [slowRaiseIndices, b, t, Nat.add_sub_cancel]
  rw [slowRaise, hSum, show Q * R * Q = Q * R * (∑ i ∈ Finset.range (b+1), P i) from
    congrArg (Q * R * ·) hQ, Finset.mul_sum, Finset.sum_range_succ, hstep, hLast,
    zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hSub : {((i+1 : ℕ) : ℝ)} ⊆ Iic t :=
    singleton_subset_iff.mpr ((Nat.cast_le.mpr (show i+1 ≤ b from Finset.mem_range.mp hi)).trans
      (Nat.floor_le ht))
  have hKeep : Q * P (i+1) = P (i+1) := by
    change N.P (Iic t) * N.P _ = N.P _
    rw [← N.inter _ _ measurableSet_Iic (measurableSet_singleton _), inter_eq_right.mpr hSub]
  rw [hstep, hKeep]
  exact (slow_mixed_raise_shift c cut hlo hhi hr n i).symm

end QG.Scalar.Integration.RegisteredSplitting
