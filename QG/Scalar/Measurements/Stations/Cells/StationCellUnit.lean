import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul

/-! Smooth normalization of a nonzero kernel section near a cell centre. -/

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A smooth kernel section that is nonzero at the centre has a smooth
unit normalization on an open neighbourhood. -/
theorem stationCellUnit {E ι ρ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {U : Set E} (hU : IsOpen U) (A : E → Matrix ρ ι ℝ) (v : E → ι → ℝ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun p => v p i) U)
    (hKer : ∀ p ∈ U, (A p).mulVec (v p) = 0)
    (x : E) (hx : x ∈ U) (hne : ∃ i, v x i ≠ 0) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ w : E → ι → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun p => w p i) V) ∧
      ∀ p ∈ V, (A p).mulVec (w p) = 0 ∧ ∑ i, (w p i) ^ 2 = 1 := by
  let q (p : E) : ℝ := ∑ i, (v p i) ^ 2
  have hq : ContDiffOn ℝ ∞ q U := ContDiffOn.sum fun i _ => (hv i).pow 2
  have hqx : 0 < q x := by
    obtain ⟨i, hi⟩ := hne
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (v x j)) (Finset.mem_univ i))
  let V := U ∩ q ⁻¹' Ioi 0
  have hV : V ⊆ U := inter_subset_left
  have hPos (p : E) (hp : p ∈ V) : 0 < q p := hp.2
  have hSqrt : ContDiffOn ℝ ∞ (fun p => Real.sqrt (q p)) V :=
    (hq.mono hV).sqrt fun p hp => (hPos p hp).ne'
  have hInv : ContDiffOn ℝ ∞ (fun p => (Real.sqrt (q p))⁻¹) V :=
    hSqrt.inv fun p hp => (Real.sqrt_pos.mpr (hPos p hp)).ne'
  let w (p : E) : ι → ℝ := (Real.sqrt (q p))⁻¹ • v p
  refine ⟨V, hq.continuousOn.isOpen_inter_preimage hU isOpen_Ioi, ⟨hx, hqx⟩, hV,
    w, fun i => hInv.mul ((hv i).mono hV), ?_⟩
  intro p hp
  constructor
  · calc
      (A p).mulVec (w p) = (Real.sqrt (q p))⁻¹ • (A p).mulVec (v p) := Matrix.mulVec_smul _ _ _
      _ = 0 := by rw [hKer p (hV hp), smul_zero]
  · change ∑ i, ((Real.sqrt (q p))⁻¹ * v p i) ^ 2 = 1
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    change ((Real.sqrt (q p))⁻¹) ^ 2 * q p = 1
    rw [inv_pow, Real.sq_sqrt (hPos p hp).le, inv_mul_cancel₀ (hPos p hp).ne']


end QG.Scalar.Measurements.Stations
