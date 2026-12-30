import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

/-! The kinetic contribution vanishes on compact auxiliary tests in the flat gauge. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry

/-- Compact auxiliary tests annihilate the canonical kinetic pairing of
a gauge-preserving rate. Only local spatial smoothness of the metric
rate is needed. -/
theorem compactAuxiliary_kinetic_pairing_zero {X : Space3 → Direction} {v : Potentials}
    (hm : MatSmooth 1 (fun x => (X x).metric))
    (hs : ∀ x, (X x).metric.IsSymm) (hg : TangentToGauge X)
    (hv : CompactPotential v) :
    (∫ x, pairing (X x) ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩) = 0 := by
  let B : Metric3 := fun x => traceFree (X x).metric
  let C : Vector3 := fun j x => ∑ i : Axis, v.Y i x * B x i j
  have hB : MatSmooth 1 B := fun i j => (hm i j).sub
    ((contDiff_const.mul (ContDiff.sum fun k _ => hm k k)).div_const _)
  have hS (x : Space3) : (B x).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [B, traceFree, Matrix.of_apply, (hs x).apply i j, kr, eq_comm (a := j) (b := i)]
  have hT (x : Space3) : (B x).trace = 0 := by
    simp [B, traceFree, Matrix.trace, kr, Axis, Finset.sum_sub_distrib]
    ring
  have hLong (x : Space3) : (longitudinalAt v.Y x).trace = 0 := by
    simp [longitudinalAt, Matrix.trace, longitudinal, divergence, kr, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Axis]
    ring
  have hC : Current C := fun j =>
    ContDiff.sum fun i _ => ((hv.2 i).2 1).mul (hB i j)
  have hCK (j : Axis) : HasCompactSupport (C j) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i : Axis => (hv.2 i).1) (fun x hx => by
        by_contra h
        have hY (i : Axis) : v.Y i x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
        exact hx (by simp [C, hY]))
  have hDiv (x : Space3) : divergence C x =
      ∑ i : Axis, ∑ j : Axis, B x i j * partialD (v.Y i) j x := by
    have hD (j : Axis) : partialD (C j) j x =
        ∑ i : Axis, (v.Y i x * entryD B j i j x + B x i j * partialD (v.Y i) j x) := by
      unfold C
      have hj (i : Axis) := ((hv.2 i).2 1).differentiable one_ne_zero x
      have hb (i : Axis) := (hB i j).differentiable one_ne_zero x
      rw [partialD_sum _ (f := fun i y => v.Y i y * B y i j) (fun i _ => (hj i).mul (hb i))]
      exact Finset.sum_congr rfl fun i _ => partialD_mul (hj i) (hb i) _
    rw [divergence]
    simp_rw [hD]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, show ∀ i, (∑ j, entryD B j i j x) = 0 from
      fun i => hg.2 i x, mul_zero, zero_add]
  have hPair (x : Space3) : dot3 (B x) (longitudinalAt v.Y x) =
      2 * ∑ i : Axis, ∑ j : Axis, B x i j * partialD (v.Y i) j x := by
    have hSwap : (∑ i, ∑ j, B x i j * partialD (v.Y j) i x) =
        ∑ i, ∑ j, B x i j * partialD (v.Y i) j x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [(hS x).apply i j]
    have hTrace : (∑ i, ∑ j, B x i j * (2 / 3 * kr i j * divergence v.Y x)) = 0 := by
      simp only [← mul_assoc, ← Finset.sum_mul]
      simp [kr, ← Finset.sum_mul, show (∑ i, B x i i) = 0 from hT x]
    simp only [dot3, longitudinalAt, Matrix.of_apply, longitudinal, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hTrace, sub_zero, hSwap, two_mul]
  have hEq (x : Space3) :
      pairing (X x) ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩ = 2 * divergence C x := by
    rw [potential_pairing_value, hg.1 x, mul_zero, sub_zero,
      ← traceFree_pair (X x).metric _ (hLong x), hPair, hDiv]
  simp_rw [hEq]
  rw [integral_const_mul, (compact_current_integral hC hCK).2, mul_zero]

end QG.Scalar.Fields
