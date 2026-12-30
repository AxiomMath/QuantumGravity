import QG.Scalar.Measurements.Stations.Readout.StationRowExchange
import QG.Scalar.Measurements.Stations.Readout.StationFieldStock
import QG.Scalar.Measurements.Stations.Pulses.StationFieldAxes

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical BigOperators Matrix

namespace QG.Scalar.Measurements.Stations

open private pulseSharpAdd pulseSharpSub pulseSharpMul pulseSharpSharp
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

set_option autoImplicit false

variable {α β γ τ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype τ]

/-- Restrict the columns to the embedded modes, keeping both quadratures. -/
def stationRowRestrict (G : Matrix (AxisIndex α) (AxisIndex β) ℝ) (e : τ → β) :
    Matrix (AxisIndex α) (AxisIndex τ) ℝ :=
  G.submatrix id (fun j => (e j.1,j.2))

omit [Fintype α] [Fintype τ] in
private theorem stationRowRestrict_eq_mul (G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (e : τ → β) : stationRowRestrict G e = G * stationStockAxes e := by
  ext i j
  simp [stationRowRestrict, Matrix.mul_apply, stationStockAxes, mul_ite]

open scoped Matrix.Norms.L2Operator in
/-- Restricting the columns to an injective list of modes is contractive. -/
theorem stationRowRestrict_norm (G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (e : τ → β) (he : Function.Injective e) : ‖stationRowRestrict G e‖ ≤ ‖G‖ := by
  rw [stationRowRestrict_eq_mul]
  exact (Matrix.l2_opNorm_mul G (stationStockAxes e)).trans
    (mul_le_of_le_one_right (norm_nonneg G) (stationStockAxes_norm e he))

private theorem stationRowRestriction_stockSharp (e : τ → β) :
    symplecticAdjoint (stationStockAxes e) = (stationStockAxes e)ᵀ := by
  let E := stationStockAxes e
  have hComm : Eᵀ * symplecticMatrix β = symplecticMatrix τ * Eᵀ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    change (∑ k : AxisIndex β, (if k = (e i.1,i.2) then (1:ℝ) else 0) *
      symplecticMatrix β k j) =
      ∑ k : AxisIndex τ, symplecticMatrix τ i k * (if j = (e k.1,k.2) then 1 else 0)
    calc
      _ = symplecticMatrix β (e i.1,i.2) j := by simp [ite_mul]
      _ = symplecticMatrix τ i (i.1,!i.2) * (if j = (e i.1,!i.2) then 1 else 0) := by
        rcases i with ⟨i,s⟩
        rcases j with ⟨j,t⟩
        cases s <;> cases t <;> simp [symplecticMatrix, eq_comm]
      _ = _ := by
        symm
        apply Finset.sum_eq_single (i.1,!i.2)
        · intro k _ hk
          have hZero : symplecticMatrix τ i k = 0 := by
            rcases i with ⟨i,s⟩
            rcases k with ⟨k,t⟩
            cases s <;> cases t <;> simp_all [symplecticMatrix, eq_comm]
          rw [hZero, zero_mul]
        · simp
  change -symplecticMatrix τ * Eᵀ * symplecticMatrix β = Eᵀ
  rw [Matrix.mul_assoc, hComm, ← Matrix.mul_assoc, Matrix.neg_mul, station_symplectic_sq,
    neg_neg, Matrix.one_mul]

omit [Fintype β] in
private theorem stationRowRestriction_stockBlock (r : β → ℕ) (n : ℕ) (e : τ → β)
    (he : Function.Injective e) (hr : ∀ j, j ∈ Set.range e ↔ r j = n) :
    stationStockAxes e * (stationStockAxes e)ᵀ = stationRowBlock (fun i : AxisIndex β => r i.1) n := by
  let E (j : AxisIndex τ) : AxisIndex β := (e j.1,j.2)
  have hE : Function.Injective E := by
    intro j k h
    exact Prod.ext (he (congrArg Prod.fst h)) (congrArg (fun p : AxisIndex β => p.2) h)
  ext i j
  rw [Matrix.mul_apply]
  simp only [stationStockAxes, Matrix.of_apply, Matrix.transpose_apply, stationRowBlock,
    Matrix.diagonal_apply]
  change (∑ k : AxisIndex τ, (if i = E k then (1:ℝ) else 0) *
    (if j = E k then 1 else 0)) = _
  by_cases hij : i = j
  · subst j
    by_cases hi : r i.1 = n
    · obtain ⟨k,hk⟩ := (hr i.1).mpr hi
      have hAxis : E (k,i.2) = i := Prod.ext hk rfl
      have hEq (l : AxisIndex τ) : i = E l ↔ (k,i.2) = l := by
        rw [← hAxis]
        exact hE.eq_iff
      simp [hi, hEq]
    · have hMiss (k : AxisIndex τ) : i ≠ E k := fun h =>
        hi ((hr i.1).mp ⟨k.1, (congrArg Prod.fst h).symm⟩)
      simp [hi, hMiss]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hi : i = E k
    · have hj : j ≠ E k := fun h => hij (hi.trans h.symm)
      simp [hj]
    · simp [hi]

/-- The adjoint of the physical field update is the chronological row update. -/
theorem stationRowRestriction (G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (P : Matrix (AxisIndex γ) (AxisIndex α) ℝ) (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
    (r : β → ℕ) (n : ℕ) (e : τ → β) (he : Function.Injective e)
    (hr : ∀ j, j ∈ Set.range e ↔ r j = n) :
    let A := stationRowRestrict G e
    let B := stationRowRestrict Z e
    symplecticAdjoint (P + (B - P*A)*symplecticAdjoint A) =
      symplecticAdjoint P + G * stationRowBlock (fun i : AxisIndex β => r i.1) n *
        (symplecticAdjoint Z - symplecticAdjoint G * symplecticAdjoint P) := by
  intro A B
  have hA : A = G * stationStockAxes e := stationRowRestrict_eq_mul G e
  have hB : B = Z * stationStockAxes e := stationRowRestrict_eq_mul Z e
  rw [pulseSharpAdd, pulseSharpMul, pulseSharpSharp, pulseSharpSub, pulseSharpMul P A, hA, hB]
  simp only [pulseSharpMul, stationRowRestriction_stockSharp]
  rw [Matrix.mul_assoc (stationStockAxes e)ᵀ (symplecticAdjoint G) (symplecticAdjoint P),
    ← Matrix.mul_sub, ← Matrix.mul_assoc (G * stationStockAxes e),
    Matrix.mul_assoc G (stationStockAxes e), stationRowRestriction_stockBlock r n e he hr]

end QG.Scalar.Measurements.Stations
