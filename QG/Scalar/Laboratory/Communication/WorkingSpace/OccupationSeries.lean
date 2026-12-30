import QG.Scalar.Laboratory.Communication.Probes.PlaneDamping
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowOrders
import QG.Scalar.Laboratory.Controls.StockState

/-! Absolute convergence in the energy graph for occupation matrix units. -/

noncomputable section
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory.OccupationSeries

open ScalarModel Recognition Spectral
open private columnsHilbertSum from QG.Scalar.Laboratory.Controls.StockState

variable {ι : Type} [Fintype ι] {H : Hilbert}

def wt (a : ι → ℕ) : ℝ := 1 + ∑ i, (a i : ℝ)

theorem wt_ge_one (a : ι → ℕ) : 1 ≤ wt a :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg (a i)))

theorem wt_pos (a : ι → ℕ) : 0 < wt a :=
  zero_lt_one.trans_le (wt_ge_one a)

@[simp] theorem wt_zero : wt (0 : ι → ℕ) = 1 := by simp [wt]

def decay (a : ι → ℕ) : ℝ := (wt a ^ (2 * Fintype.card ι + 2))⁻¹

theorem decay_summable : Summable (decay : (ι → ℕ) → ℝ) :=
  PlaneDamping.summable_inverse_weight

theorem decay_nonneg (a : ι → ℕ) : 0 ≤ decay a :=
  inv_nonneg.mpr (pow_nonneg (wt_pos a).le _)

theorem decay_le_one (a : ι → ℕ) : decay a ≤ 1 :=
  (inv_anti₀ zero_lt_one (one_le_pow₀ (wt_ge_one a))).trans_eq inv_one

theorem decay_anti {a b : ι → ℕ} (h : wt a ≤ wt b) : decay b ≤ decay a :=
  inv_anti₀ (pow_pos (wt_pos a) _) (pow_le_pow_left₀ (wt_pos a).le h _)

def dampingOrder (ι : Type) [Fintype ι] (d : ℕ) : ℕ :=
  2 * d + (2 * Fintype.card ι + 2)

def matrixUnit (D : Columns H (ι → ℕ)) (a b : ι → ℕ) : Op H :=
  (D.V a).toContinuousLinearMap.comp (D.V b).toContinuousLinearMap.adjoint

def UnitPrices (E : Spectrum H) (D : Columns H (ι → ℕ)) (m d : ℕ) (C : ℝ) : Prop :=
  ∀ a b, RowPrice E m m (C * wt a ^ d * wt b ^ d) (matrixUnit D a b)

def Damped (D : Columns H (ι → ℕ)) (d : ℕ) (v z : H.E) : Prop :=
  ∀ a, (D.V a).toContinuousLinearMap.adjoint z =
    wt a ^ dampingOrder ι d • (D.V a).toContinuousLinearMap.adjoint v

variable {E : Spectrum H} {D : Columns H (ι → ℕ)} {m d : ℕ}
  {C B : ℝ} {v z : H.E}

/-- A single damped term loses two factors of degree `d` and retains
the summable inverse weight of its input column. -/
theorem term_price (hC : 0 ≤ C) (hUnits : UnitPrices E D m d C)
    (hz : E.graphBound m z B) (hDamp : Damped D d v z)
    {a b : ι → ℕ} {K : ℝ} (hK : wt a ≤ K * wt b) :
    E.graphBound m (matrixUnit D a b v) (K ^ d * (C * B) * decay b) := by
  have hB := PlanePrice.bound_nonneg hz
  have hTerm := PlanePrice.bound_smul
    ((↑((wt b ^ dampingOrder ι d)⁻¹) : ℂ)) (hUnits a b hz)
  have hAct : matrixUnit D a b z = wt b ^ dampingOrder ι d • matrixUnit D a b v := by
    change D.V a ((D.V b).toContinuousLinearMap.adjoint z) = _
    rw [hDamp b]
    exact (D.V a).toContinuousLinearMap.map_smul_of_tower _ _
  have hInv : (wt b ^ dampingOrder ι d)⁻¹ • matrixUnit D a b z = matrixUnit D a b v := by
    rw [hAct, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (wt_pos b).ne'), one_smul]
  rw [Complex.coe_smul, hInv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (wt_pos b).le _))] at hTerm
  refine PlanePrice.bound_enlarge hTerm ?_
  calc
    _ ≤ (wt b ^ dampingOrder ι d)⁻¹ * (C * (K * wt b) ^ d * wt b ^ d * B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos a).le hK _) hC)
            (pow_nonneg (wt_pos b).le _)) hB)
        (inv_nonneg.mpr (pow_nonneg (wt_pos b).le _))
    _ = _ := by
      simp only [dampingOrder, decay, two_mul, pow_add, mul_pow]
      field_simp [(wt_pos b).ne']

/-- Sum a prescribed scalar majorant in the closed graph of the
spectral power. -/
theorem graph_bound_of_hasSum {α : Type} {f : α → H.E} {w : H.E} {b : α → ℝ}
    (hf : HasSum f w) (hb : Summable b) (h : ∀ i, E.graphBound m (f i) (b i)) :
    E.graphBound m w (∑' i, b i) := by
  classical
  choose g hg hNorm using h
  have hNormSum : Summable (fun i => ‖g i‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hNorm hb
  refine ⟨∑' i, g i, ?_,
    (norm_tsum_le_tsum_norm hNormSum).trans (hNormSum.tsum_le_tsum hNorm hb)⟩
  apply graphLimit (powerClosed E m) hf hNormSum.of_norm.hasSum
  apply Filter.Eventually.of_forall
  intro s
  apply graphMem.mpr
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change (0 : H.E × H.E) ∈ (E.power m).graph
    exact (E.power m).graph.zero_mem
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (E.power m).graph.add_mem (graphMem.mp (hg i)) ih

theorem column_hasSum (D : Columns H (ι → ℕ)) (v : H.E) :
    HasSum (fun a => matrixUnit D a a v) v := by
  classical
  let S := columnsHilbertSum D
  let L := S.linearIsometryEquiv
  have hCoeff (a : ι → ℕ) : (D.V a).toContinuousLinearMap.adjoint v = L v a := by
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    have ha : L.symm (lp.single 2 a u) = D.V a u := S.linearIsometryEquiv_symm_apply_single u
    change ⟪D.V a u, v⟫_ℂ = ⟪u, L v a⟫_ℂ
    rw [← ha, ← L.inner_map_map, L.apply_symm_apply, lp.inner_single_left]
  have hs := S.hasSum_linearIsometryEquiv_symm (L v)
  change HasSum _ (L.symm (L v)) at hs
  simpa only [matrixUnit, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, hCoeff, L.symm_apply_apply] using hs

theorem writer_hasSum (D : Columns H (ι → ℕ)) (W : Op H) (f : (ι → ℕ) → ι → ℕ)
    (hW : ∀ a u, W (D.V a u) = D.V (f a) u) (v : H.E) :
    HasSum (fun a => matrixUnit D (f a) a v) (W v) ∧
      HasSum (fun a => matrixUnit D a (f a) v) (W.adjoint v) := by
  have hAdj (a : ι → ℕ) :
      (D.V a).toContinuousLinearMap.adjoint.comp W.adjoint =
        (D.V (f a)).toContinuousLinearMap.adjoint := by
    rw [← ContinuousLinearMap.adjoint_comp]
    congr 1
    exact ContinuousLinearMap.ext (hW a)
  constructor
  · simpa only [matrixUnit, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hW] using
      (column_hasSum D v).mapL W
  · have hCoeff (a : ι → ℕ) :
        (D.V a).toContinuousLinearMap.adjoint (W.adjoint v) =
          (D.V (f a)).toContinuousLinearMap.adjoint v := DFunLike.congr_fun (hAdj a) v
    simpa only [matrixUnit, ContinuousLinearMap.comp_apply, hCoeff] using
      column_hasSum D (W.adjoint v)

end QG.Scalar.Measurements.Laboratory.OccupationSeries
