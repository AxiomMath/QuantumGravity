import QG.Scalar.Scattering.UpperClock.Calibration.FittedJointPowers
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrameEnds

/-! Graph bounds for a unitary acting inside each upper cell, and the
degree-twelve count support for the source–active exchange. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Recognition QG.Spectral
open Canonical RadialDelay UpperClock CellFrame
open private upperEnergyEvent upperEnergy_partition from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds
open private upperMass_pos upperEdge_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private hasSum_fixed_of_termwise spectralEvent_mul_subset
  from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupport
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

variable {c : Constants} {x : Realized c} {M : Canonical.RadialDelay.UpperMesh}

private theorem cellProjection_eq_zero_above {D : ℝ} {j : ℕ}
    (hD : D < c.mass * M.edge j) {v : x.H.E} (hv : boundedEnergy x D v) :
    cellProjection x M j v = 0 := by
  rw [← hv]
  change (x.F.energy.P (cellEvent c M j) * x.F.energy.P (Iic D)) v = 0
  have hempty : cellEvent c M j ∩ Iic D = ∅ := by
    rw [cellEvent_eq_Ico]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨ha, hb⟩
    exact hD.not_ge (ha.1.trans hb)
  rw [← x.F.energy.inter _ _ (cellEvent_measurable c M j) measurableSet_Iic, hempty]
  exact (lawZero x.F.energy MeasurableSet.empty v).mp measure_empty

/-- Preserving the upper cells and fixing the lower interval implies a common
affine free-energy band. The cell edge ratio gives the factor two. -/
theorem boundedEnergy_of_upperCells (U : Unitary x.H x.H)
    (hcell : ∀ j, Commute (unitaryOp U) (cellProjection x M j))
    (hbelow : ∀ v, U (x.F.energy.P (Iio (c.mass * M.B)) v) = x.F.energy.P (Iio (c.mass * M.B)) v)
    (D : ℝ) (hD : 0 ≤ D) (v : x.H.E) (hv : boundedEnergy x D v) :
    boundedEnergy x (2 * (1 + D)) (U v) := by
  let A := x.F.energy
  let L := A.P (Iio (c.mass * M.B))
  apply hasSum_fixed_of_termwise _ ((upperEnergy_partition x M v).mapL (unitaryOp U))
  intro i
  cases i with
  | zero =>
    change boundedEnergy x (2 * (1 + D)) (U (L v))
    rw [hbelow]
    apply boundedEnergy_mono (show D ≤ 2 * (1 + D) by linarith)
    change (A.P (Iic D) * L) v = L v
    rw [(projectionsCommute A measurableSet_Iic (measurableSet_Iio (a := c.mass * M.B))).eq,
      mul_apply_eq_comp, hv]
  | succ j =>
    let P := cellProjection x M j
    change boundedEnergy x (2 * (1 + D)) (U (P v))
    by_cases hj : c.mass * M.edge j ≤ D
    · have hPU : P (U (P v)) = U (P v) := by
        have hc : U (P (P v)) = P (U (P v)) := DFunLike.congr_fun (hcell j).eq (P v)
        exact hc.symm.trans (congrArg U (DFunLike.congr_fun (cellProjection_idempotent x M j) v))
      have hb := cellProjection_boundedEnergy x M j (U (P v))
      rw [hPU] at hb
      have hr := mul_le_mul_of_nonneg_left (M.ratios j) (upperMass_pos c).le
      exact boundedEnergy_mono (by linarith) hb
    · rw [show P v = 0 from cellProjection_eq_zero_above (lt_of_not_ge hj) hv, map_zero]
      exact map_zero _

/-- The same energy support bound holds in both directions. -/
theorem boundedEnergy_pair_of_upperCells (U : Unitary x.H x.H)
    (hcell : ∀ j, Commute (unitaryOp U) (cellProjection x M j))
    (hbelow : ∀ v, U (x.F.energy.P (Iio (c.mass * M.B)) v) = x.F.energy.P (Iio (c.mass * M.B)) v)
    (D : ℝ) (hD : 0 ≤ D) (v : x.H.E) (hv : boundedEnergy x D v) :
    boundedEnergy x (2 * (1 + D)) (U v) ∧ boundedEnergy x (2 * (1 + D)) (U.symm v) := by
  refine ⟨boundedEnergy_of_upperCells U hcell hbelow D hD v hv, ?_⟩
  apply boundedEnergy_of_upperCells (M := M) U.symm _ _ D hD v hv
  · intro j
    apply ContinuousLinearMap.ext
    intro w
    apply U.injective
    change U (U.symm (cellProjection x M j w)) = U (cellProjection x M j (U.symm w))
    rw [U.apply_symm_apply, show ∀ z, U (cellProjection x M j z) =
      cellProjection x M j (U z) from DFunLike.congr_fun (hcell j).eq, U.apply_symm_apply]
  · intro w
    exact U.symm_apply_eq.mpr (hbelow w).symm

private theorem swap_eq_inverse {X : Op x.H} (F : CellFrame.Data x M X) : F.swap.symm = F.swap := by
  ext v
  let w := v - F.Qa v - F.Pa v
  have hQ : F.Qa w = 0 := by
    dsimp only [w]
    rw [map_sub, map_sub, show F.Qa (F.Qa v) = F.Qa v from
      DFunLike.congr_fun F.sourceProjection.2 v, show F.Qa (F.Pa v) = 0 from
      DFunLike.congr_fun F.orthogonal.1 v, sub_self, sub_zero]
  have hP : F.Pa w = 0 := by
    dsimp only [w]
    rw [map_sub, map_sub, show F.Pa (F.Qa v) = 0 from
      DFunLike.congr_fun F.orthogonal.2 v, show F.Pa (F.Pa v) = F.Pa v from
      DFunLike.congr_fun F.activeProjection.2 v, sub_zero, sub_self]
  have hsplit : F.Qa v + F.Pa v + w = v := by dsimp [w]; abel
  calc
    F.swap.symm v = F.swap.symm (F.Qa v + F.Pa v + w) := congrArg F.swap.symm hsplit.symm
    _ = F.swap v := by
      rw [map_add, map_add, F.swap_inverse_source, F.swap_inverse_active,
        F.swap_inverse_complement hQ hP, F.swap_apply]

private theorem cellSwap_source_count {X : Op x.H} (F : CellFrame.Data x M X)
    (j : ℕ) (v : x.H.E) :
    finiteCount x ⌊(1 + M.edge (j+1)) ^ (12 : ℕ)⌋₊ (cellProjection x M j (F.Qa v)) := by
  let r := (1 + M.edge (j+1)) ^ (12 : ℕ)
  have hcut : x.F.number.P (Icc 4 r) (cellProjection x M j (F.Qa v)) =
      cellProjection x M j (F.Qa v) := DFunLike.congr_fun (F.sourceCount j) v
  -- Number is supported on the natural counts, so the integer cap is exact.
  apply (finiteCount_iff _ _).mpr
  intro n hn
  have hf : ∀ᵐ q ∂volume,
      x.F.wave n (x.F.number.P (Icc 4 r) (cellProjection x M j (F.Qa v))) q = 0 := by
    filter_upwards [x.F.count (Icc 4 r) measurableSet_Icc n (cellProjection x M j (F.Qa v))]
      with q hq
    have hn' : ¬ (n : ℝ) ∈ Icc 4 r := fun h => hn.not_ge (Nat.le_floor h.2)
    simpa only [hn', ite_false] using hq
  rw [hcut] at hf
  exact hf

private theorem cellSwap_active_count {X : Op x.H} (F : CellFrame.Data x M X)
    {v : x.H.E} (hv : F.Pa v = v) : finiteCount x 3 v := by
  have hn : x.F.number.P ({(3 : ℝ)} : Set ℝ) v = v := by
    have h : x.F.number.P ({(3 : ℝ)} : Set ℝ) (F.Pa v) = F.Pa v :=
      DFunLike.congr_fun F.activeCount v
    simpa only [hv] using h
  change x.F.number.P (Iic (3 : ℝ)) v = v
  conv_lhs => rw [← hn]
  change (x.F.number.P (Iic (3 : ℝ)) * x.F.number.P ({(3 : ℝ)} : Set ℝ)) v = v
  rw [spectralEvent_mul_subset _ measurableSet_Iic (measurableSet_singleton _)
    (singleton_subset_iff.mpr (mem_Iic.mpr (le_rfl : (3 : ℝ) ≤ 3))), hn]

private theorem cellSwap_count {X : Op x.H} (F : CellFrame.Data x M X)
    (j n m : ℕ) (v : x.H.E) (hv : finiteCount x n v)
    (hn : n ≤ m) (h3 : 3 ≤ m) (hm : ⌊(1 + M.edge (j+1)) ^ (12 : ℕ)⌋₊ ≤ m) :
    finiteCount x m (F.swap (cellProjection x M j v)) := by
  let G := cellProjection x M j
  let w := G v
  have hcell : ∀ z, F.swap (G z) = G (F.swap z) := fun z =>
    DFunLike.congr_fun (F.cells j).2.2.2.eq z
  have hA (z : x.H.E) : F.Pa (G z) = G (F.Pa z) :=
    DFunLike.congr_fun (F.cells j).2.1.eq z
  have hQ : F.Qa w = G (F.Qa v) := DFunLike.congr_fun (F.cells j).1.eq v
  have hP : F.Pa (F.Pa w) = F.Pa w := DFunLike.congr_fun F.activeProjection.2 w
  have hPw : finiteCount x m (F.Pa w) := finiteCount_mono h3 (cellSwap_active_count F hP)
  have hQw : finiteCount x m (F.Qa w) := by
    rw [hQ]
    exact finiteCount_mono hm (cellSwap_source_count F j v)
  have hJ : F.Pa (F.Jw (F.Qa w)) = F.Jw (F.Qa w) := DFunLike.congr_fun F.image_source w
  have hJc : finiteCount x m (F.Jw (F.Qa w)) := finiteCount_mono h3 (cellSwap_active_count F hJ)
  have hK : F.Jw.adjoint (F.Pa w) = G (F.Qa (F.Jw.adjoint v)) := by
    have h : F.Jw.adjoint (F.Pa v) = F.Qa (F.Jw.adjoint v) :=
      DFunLike.congr_fun F.adjoint_active v
    calc
      _ = F.swap (F.Pa w) := (F.swap_active w).symm
      _ = G (F.swap (F.Pa v)) := by rw [show F.Pa w = G (F.Pa v) from hA v, hcell]
      _ = G (F.Qa (F.Jw.adjoint v)) := by rw [F.swap_active, h]
  have hKc : finiteCount x m (F.Jw.adjoint (F.Pa w)) := by
    rw [hK]
    exact finiteCount_mono hm (cellSwap_source_count F j _)
  have hw : finiteCount x m w := finiteCount_mono hn (cellProjection_count x M j n hv)
  change x.F.number.P (Iic (m : ℝ)) (F.swap w) = F.swap w
  rw [F.swap_apply, map_add, map_add, map_sub, map_sub, hJc, hKc, hw, hQw, hPw]

private def swapCountConstant (c : Constants) : ℝ := 3 + (1 + 2 / c.mass) ^ (12 : ℕ)

private theorem swapCountSupport {ϑ : LogMass.Cutoff} {d : Design c M}
    {V : CellReserve.Data x M ϑ} (R : Canonical.UpperClock.Data d V) :
    FittedCountSupport x R.frame.swap (swapCountConstant c) 12 := by
  intro n D hD v hv hDv
  let K := swapCountConstant c
  let m := n + ⌊K * (1 + D)^12⌋₊
  have hmass := upperMass_pos c
  have hK0 : 0 ≤ (1 + 2 / c.mass) ^ (12 : ℕ) := by positivity
  have hm3 : 3 ≤ m := by
    have h : (3 : ℝ) ≤ K * (1 + D)^12 := by
      exact (show (3 : ℝ) ≤ K from le_add_of_nonneg_right hK0).trans
        (le_mul_of_one_le_right (by dsimp [K, swapCountConstant]; positivity)
          (one_le_pow₀ (by linarith)))
    exact (Nat.le_floor h).trans (Nat.le_add_left _ _)
  change x.F.number.P (Iic (m : ℝ)) (R.frame.swap v) = R.frame.swap v
  apply hasSum_fixed_of_termwise _ ((upperEnergy_partition x M v).mapL (unitaryOp R.frame.swap))
  intro i
  cases i with
  | zero =>
    let L := x.F.energy.P (Iio (c.mass * M.B))
    change finiteCount x m (R.frame.swap (L v))
    rw [(R.below v).2.1]
    apply finiteCount_mono (Nat.le_add_right n _) (N := n)
    change (x.F.number.P (Iic (n : ℝ)) * L) v = L v
    rw [(energy_number_commute x measurableSet_Iio measurableSet_Iic).eq.symm, mul_apply_eq_comp, hv]
  | succ j =>
    change finiteCount x m (R.frame.swap (cellProjection x M j v))
    by_cases hj : c.mass * M.edge j ≤ D
    · apply cellSwap_count R.frame j n m v hv (Nat.le_add_right n _) hm3
      have hDdiv : M.edge j ≤ D / c.mass := (le_div_iff₀ hmass).mpr (by simpa only [mul_comm] using hj)
      have he : M.edge (j+1) ≤ 2 * (D / c.mass) :=
        (M.ratios j).trans (mul_le_mul_of_nonneg_left hDdiv (by norm_num))
      have hbase : 1 + M.edge (j+1) ≤ (1 + 2 / c.mass) * (1 + D) := by
        have hratio : 0 ≤ 2 / c.mass := by positivity
        rw [show 2 * (D / c.mass) = (2 / c.mass) * D by ring] at he
        nlinarith
      have hcap := pow_le_pow_left₀ (by linarith [upperEdge_pos M (j+1)]) hbase 12
      rw [mul_pow] at hcap
      exact (Nat.floor_mono (hcap.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num)) (by positivity)))).trans (Nat.le_add_left _ _)
    · rw [cellProjection_eq_zero_above (lt_of_not_ge hj) hDv, map_zero]
      exact map_zero _

/-- The source–active swap has the canonical energy and joint-power graphs in
both directions, with common input order `12 * p` for the positive joint powers. -/
theorem swap_graphs {ϑ : LogMass.Cutoff} {d : Design c M}
    {V : CellReserve.Data x M ϑ} (R : Canonical.UpperClock.Data d V) :
    GraphControl x.F.energy R.frame.swap ∧ GraphControl x.F.energy R.frame.swap.symm ∧
      Canonical.DS.jointPowers x.F R.frame.swap ∧ Canonical.DS.jointPowers x.F R.frame.swap.symm := by
  have hE := boundedEnergy_of_upperCells R.frame.swap (fun j => (R.frame.cells j).2.2.2)
    (fun v => (R.below v).2.1)
  have hK : 0 ≤ swapCountConstant c := by unfold swapCountConstant; positivity
  obtain ⟨he, hp⟩ := graphControl_jointPowers_of_support R.frame.swap (k := 12)
    (by decide) hK (by norm_num : (1 : ℝ) ≤ 2) (swapCountSupport R) hE
  rw [swap_eq_inverse R.frame]
  exact ⟨he, he, hp, hp⟩

end QG.Scalar.Scattering
