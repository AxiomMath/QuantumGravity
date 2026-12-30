import QG.Scalar.Measurements.Stations.Readout.StationRowTotal

/-! Exact chronological updates on the joined station coordinates. -/

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private pulseSharpSub pulseSharpMul pulseSharpSharp
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private stationRowRestrict_eq_mul stationRowRestriction_stockSharp
  stationRowRestriction_stockBlock from QG.Scalar.Measurements.Stations.Readout.StationRowRestriction

set_option autoImplicit false

variable {α β γ κ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]

private theorem rowTotalStep_sharpZero :
    symplecticAdjoint (0 : Matrix (AxisIndex α) (AxisIndex β) ℝ) = 0 := by
  simp [symplecticAdjoint]

private theorem rowTotalStep_sharpOne :
    symplecticAdjoint (1 : Matrix (AxisIndex α) (AxisIndex α) ℝ) = 1 := by
  rw [symplecticAdjoint, Matrix.transpose_one, mul_one, neg_mul, station_symplectic_sq, neg_neg]

/-- Each additional recorded row is implemented by the corresponding joint exchange. -/
theorem stationRowTotal_step (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
    (G : Matrix (AxisIndex α) (AxisIndex β) ℝ) (r : β → ℕ)
    (P : ℕ → Matrix (AxisIndex γ) (AxisIndex α) ℝ) (n : ℕ)
    (hX : symplecticAdjoint X * X = 1) (hZ : symplecticAdjoint Z * Z = 1)
    (hXZ : symplecticAdjoint X * Z = 0)
    (e : κ → β) (he : Function.Injective e) (hr : ∀ j, j ∈ Set.range e ↔ r j = n)
    (hStep : P (n+1) = P n + (stationRowRestrict Z e - P n * stationRowRestrict G e) *
      symplecticAdjoint (stationRowRestrict G e)) :
    let Y := stationRowPorts G r P
    let D := X * stationRowRestrict G e - stationRowRestrict Z e
    stationRowTotal X Z (P (n+1)) Y r (n+1) =
      stationRowTotal X Z (P n) Y r n * (1 - D * symplecticAdjoint D) := by
  intro Y D
  let E := stationStockAxes e
  let A := stationRowRestrict G e
  let B := stationRowRestrict Z e
  let M (k : ℕ) : Matrix (AxisIndex β) (AxisIndex β) ℝ :=
    Matrix.diagonal (fun i : AxisIndex β => if r i.1 < k then 1 else 0)
  let V := stationRowTotal X Z (P n) Y r n
  have hAE : A = G * E := stationRowRestrict_eq_mul G e
  have hBE : B = Z * E := stationRowRestrict_eq_mul Z e
  have hRow (j : κ) : r (e j) = n := (hr (e j)).mp ⟨j, rfl⟩
  have hMaskE : M n * E = 0 := by
    ext i j
    change (Matrix.diagonal (fun i : AxisIndex β => if r i.1 < n then (1:ℝ) else 0) * E) i j = 0
    rw [Matrix.diagonal_mul]
    by_cases hi : r i.1 < n
    · have hNot : i ≠ (e j.1, j.2) := by
        intro h
        exact hi.ne ((congrArg (fun k : AxisIndex β => r k.1) h).trans (hRow j.1))
      simp [E, stationStockAxes, hNot]
    · simp [hi]
  have hMaskNext : M (n+1) = M n + E * Eᵀ := by
    rw [show E * Eᵀ = stationRowBlock (fun i : AxisIndex β => r i.1) n from
      stationRowRestriction_stockBlock r n e he hr]
    dsimp only [M, stationRowBlock]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      rcases lt_trichotomy (r i.1) n with h | h | h
      · simp [h, h.ne, h.trans n.lt_succ_self]
      · simp [h]
      · simp [h.not_gt, h.ne', (Nat.succ_le_of_lt h).not_gt]
    · simp [hij]
  have hYE : Y * E = P n * A := by
    rw [show Y * E = stationRowRestrict Y e from (stationRowRestrict_eq_mul Y e).symm]
    ext i j
    change (P (r (e j.1)) * G) i (e j.1,j.2) = (P n * A) i j
    rw [hRow, hAE, ← Matrix.mul_assoc, ← stationRowRestrict_eq_mul]
    rfl
  have hZX : symplecticAdjoint Z * X = 0 := by
    simpa only [pulseSharpMul, pulseSharpSharp, rowTotalStep_sharpZero] using
      congrArg symplecticAdjoint hXZ
  have hV : V = 1 + (P n-X)*symplecticAdjoint X + (Y-Z)*M n*symplecticAdjoint Z := rfl
  have hVX : V * X = P n := by
    rw [hV]
    simp only [Matrix.add_mul, Matrix.mul_assoc, hX, hZX, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero]
    abel
  have hVZ : V * Z = Z + (Y-Z)*M n := by
    rw [hV]
    simp only [Matrix.add_mul, Matrix.mul_assoc, hXZ, hZ, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero]
  have hVB : V * B = B := by
    rw [hBE, ← Matrix.mul_assoc, hVZ, Matrix.add_mul, Matrix.mul_assoc, hMaskE, Matrix.mul_zero, add_zero]
  have hVD : V * D = P n * A - B := by
    change V * (X * A - B) = _
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hVX, hVB]
  have hDSharp : symplecticAdjoint D = symplecticAdjoint A * symplecticAdjoint X -
      symplecticAdjoint B := by
    change symplecticAdjoint (X * A - B) = _
    rw [pulseSharpSub, pulseSharpMul]
  have hBSharp : symplecticAdjoint B = Eᵀ * symplecticAdjoint Z := by
    rw [hBE, pulseSharpMul, stationRowRestriction_stockSharp]
  have hPort : (Y-Z)*E = P n*A-B := by rw [Matrix.sub_mul, hYE, hBE]
  have hField : P (n+1) - P n = (B-P n*A)*symplecticAdjoint A := by
    rw [hStep]
    change P n + (B-P n*A)*symplecticAdjoint A - P n = _
    abel
  calc
    stationRowTotal X Z (P (n+1)) Y r (n+1) =
        V + (P (n+1)-P n)*symplecticAdjoint X +
          (Y-Z)*(E*Eᵀ)*symplecticAdjoint Z := by
      change 1 + (P (n+1)-X)*symplecticAdjoint X + (Y-Z)*M (n+1)*symplecticAdjoint Z = _
      rw [hV, hMaskNext]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]
      abel
    _ = V + (B-P n*A)*symplecticAdjoint A*symplecticAdjoint X +
          (P n*A-B)*symplecticAdjoint B := by
      rw [hField, hBSharp, ← Matrix.mul_assoc (Y-Z) E Eᵀ, hPort, Matrix.mul_assoc (P n*A-B)]
    _ = V * (1 - D * symplecticAdjoint D) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc V, hVD, hDSharp]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel

/-- On an orthogonal pair of canonical frames the joint exchange is a
symplectic involution. -/
theorem stationRowSwap_symplectic (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Z : Matrix (AxisIndex γ) (AxisIndex κ) ℝ)
    (G : Matrix (AxisIndex α) (AxisIndex κ) ℝ)
    (hX : symplecticAdjoint X * X = 1) (hZ : symplecticAdjoint Z * Z = 1)
    (hXZ : symplecticAdjoint X * Z = 0) (hG : symplecticAdjoint G * G = 1) :
    let D := X * G - Z
    let V := 1 - D * symplecticAdjoint D
    symplecticAdjoint V = V ∧ V*V = 1 := by
  intro D V
  have hZX : symplecticAdjoint Z * X = 0 := by
    simpa only [pulseSharpMul, pulseSharpSharp, rowTotalStep_sharpZero] using
      congrArg symplecticAdjoint hXZ
  have hSelf : symplecticAdjoint (X * G) * (X * G) = 1 := by
    rw [pulseSharpMul, Matrix.mul_assoc, ← Matrix.mul_assoc (symplecticAdjoint X),
      hX, Matrix.one_mul, hG]
  have hLeft : symplecticAdjoint (X * G) * Z = 0 := by
    rw [pulseSharpMul, Matrix.mul_assoc, hXZ, Matrix.mul_zero]
  have hRight : symplecticAdjoint Z * (X * G) = 0 := by
    rw [← Matrix.mul_assoc, hZX, Matrix.zero_mul]
  have hD : symplecticAdjoint D * D = 1 + 1 := by
    change symplecticAdjoint (X * G - Z) * (X * G - Z) = _
    simp only [pulseSharpSub, Matrix.sub_mul, Matrix.mul_sub, hSelf, hLeft, hRight, hZ]
    abel
  let H := D * symplecticAdjoint D
  have hH : H * H = H + H := calc
    _ = D * (symplecticAdjoint D * D) * symplecticAdjoint D := by
      simp only [H, Matrix.mul_assoc]
    _ = _ := by rw [hD]; simp [H, Matrix.mul_add, Matrix.add_mul]
  constructor
  · change symplecticAdjoint (1 - D * symplecticAdjoint D) = _
    rw [pulseSharpSub, rowTotalStep_sharpOne, pulseSharpMul, pulseSharpSharp]
  · change (1-H)*(1-H) = 1
    calc
      _ = 1 - H - H + H*H := by noncomm_ring
      _ = 1 := by rw [hH]; abel

end QG.Scalar.Measurements.Stations
