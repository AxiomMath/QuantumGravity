import QG.Scalar.Measurements.Stations.Readout.StationRowRestriction
import QG.Scalar.Measurements.Stations.Readout.StationRowStability

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private pulseSharpAdd pulseSharpSub pulseSharpMul pulseSharpSharp
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

set_option autoImplicit false

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- The physical field recurrence on the finite word, with one embedding for each date. -/
def StationRowPath (G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ) (r : β → ℕ) (L : ℕ)
    (P : ℕ → Matrix (AxisIndex γ) (AxisIndex α) ℝ) : Prop :=
  ∀ n < L, ∃ (τ : Type) (_ : Fintype τ) (e : τ → β), Function.Injective e ∧
    (∀ j, j ∈ Set.range e ↔ r j = n) ∧
    P (n+1) = P n + (stationRowRestrict Z e - P n * stationRowRestrict G e) *
      symplecticAdjoint (stationRowRestrict G e)

/-- The port columns recorded at their respective exchange dates. -/
def stationRowPorts (G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (r : β → ℕ) (P : ℕ → Matrix (AxisIndex γ) (AxisIndex α) ℝ) :
    Matrix (AxisIndex γ) (AxisIndex β) ℝ :=
  Matrix.of fun i j => (P (r j.1) * G) i j

private theorem stationRowPrefix_sharpPorts (F : ℕ → Matrix (AxisIndex γ) (AxisIndex β) ℝ)
    (r : β → ℕ) :
    symplecticAdjoint (Matrix.of fun i j => F (r j.1) i j) =
      Matrix.of fun i j => symplecticAdjoint (F (r i.1)) i j := by
  ext i j
  simp only [symplecticAdjoint, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : i.1 = l.1
  · rw [h]
  · simp [symplecticMatrix, h]

private theorem stationRowPrefix_sharpDiagonal (d : β → ℝ) :
    symplecticAdjoint (Matrix.diagonal (fun i : AxisIndex β => d i.1)) =
      Matrix.diagonal (fun i : AxisIndex β => d i.1) := by
  let D := Matrix.diagonal (fun i : AxisIndex β => d i.1)
  have hComm : D * symplecticMatrix β = symplecticMatrix β * D := by
    ext i j
    dsimp only [D]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : i.1 = j.1
    · rw [h, mul_comm]
    · simp [symplecticMatrix, h]
  change (-symplecticMatrix β) * Dᵀ * symplecticMatrix β = D
  have hTranspose : Dᵀ = D := Matrix.diagonal_transpose _
  rw [hTranspose, Matrix.mul_assoc, hComm, ← Matrix.mul_assoc, Matrix.neg_mul,
    station_symplectic_sq, neg_neg, Matrix.one_mul]

/-- Uniform operator and Hilbert–Schmidt stability in the forward coordinates of the
physical exchanges, both at the chronological port output and at every field prefix. -/
theorem stationRowPrefix {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (A G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
      (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ),
    symplecticAdjoint A * A = 1 → ‖A‖ ≤ M → ‖G‖ ≤ M → ‖Z‖ ≤ M →
    ∀ (r : β → ℕ) (L k : ℕ), (∀ i, r i < L) → L ≤ 2^k →
    ∀ {δ ν : ℝ}, ‖G-A‖ ≤ δ → δ ≤ ν → (k:ℝ)*(2*M*δ) ≤ ν → ν ≤ 1/2 →
    ∀ (P : ℕ → Matrix (AxisIndex γ) (AxisIndex α) ℝ),
    ‖P 0‖ ≤ M → StationRowPath G Z r L P →
    let Y := stationRowPorts G r P
    let Y₀ := P 0 * A
    let Q := fun n => P 0 + (Z-Y₀) *
      Matrix.diagonal (fun i : AxisIndex β => if r i.1 < n then (1:ℝ) else 0) *
      symplecticAdjoint A
    ‖Y‖ ≤ C ∧ ‖Y-Y₀‖ ≤ C*ν ∧
      stationHilbertSchmidt (Y-Y₀) ≤ C*stationHilbertSchmidt (G-A) ∧
    ∀ n ≤ L, ‖P n‖ ≤ C ∧ ‖P n-Q n‖ ≤ C*ν ∧
      stationHilbertSchmidt (P n-Q n) ≤ C*stationHilbertSchmidt (G-A) := by
  obtain ⟨C, hC, hStable⟩ := stationRowStability hM
  refine ⟨C, hC, ?_⟩
  intro α β γ _ _ _ A G Z hA ha hg hz r L k hr hL δ ν hd hδ hk hν P hp hPath Y Y₀ Q
  let x (n : ℕ) := symplecticAdjoint (P (min n L))
  let z := symplecticAdjoint Z
  have hStep (n : ℕ) : x (n + 1) = x n + G * stationRowBlock (fun i : AxisIndex β => r i.1) n *
      (z - symplecticAdjoint G * x n) := by
    by_cases hn : n < L
    · obtain ⟨τ, hτ, e, he, hRange, hUpdate⟩ := hPath n hn
      let _ : Fintype τ := hτ
      dsimp only [x]
      rw [Nat.min_eq_left hn, Nat.min_eq_left hn.le, hUpdate]
      exact stationRowRestriction G (P n) Z r n e he hRange
    · have hn' : L ≤ n := Nat.le_of_not_gt hn
      have hEmpty (i : AxisIndex β) : r i.1 ≠ n := ((hr i.1).trans_le hn').ne
      have hBlock : stationRowBlock (fun i : AxisIndex β => r i.1) n = 0 := by
        simp only [stationRowBlock, hEmpty, ite_false, Matrix.diagonal_zero]
      simp [x, Nat.min_eq_right hn', Nat.min_eq_right (hn'.trans n.le_succ), hBlock]
  have hx (n : ℕ) (hn : n ≤ L) : x n = symplecticAdjoint (P n) := by
    simp only [x, Nat.min_eq_left hn]
  have hx0 := hx 0 (Nat.zero_le L)
  let y := Matrix.of fun i j => (symplecticAdjoint G * x (r i.1)) i j
  let y₀ := symplecticAdjoint A * x 0
  let x₀ (n : ℕ) := x 0 + A * Matrix.diagonal
    (fun i : AxisIndex β => if r i.1 < n then (1:ℝ) else 0) * (z - y₀)
  have hY : symplecticAdjoint Y = y := by
    dsimp only [Y, stationRowPorts, y]
    rw [stationRowPrefix_sharpPorts (fun n => P n * G) r]
    ext i j
    simp only [Matrix.of_apply, pulseSharpMul, hx _ (hr _).le]
  have hY₀ : symplecticAdjoint Y₀ = y₀ := by
    simp only [Y₀, y₀, pulseSharpMul, hx0]
  have hQ (n : ℕ) : symplecticAdjoint (Q n) = x₀ n := by
    dsimp only [Q, x₀]
    rw [pulseSharpAdd, pulseSharpMul, pulseSharpSharp, pulseSharpMul,
      stationRowPrefix_sharpDiagonal (fun i => if r i < n then 1 else 0),
      pulseSharpSub, hY₀, hx0, Matrix.mul_assoc]
  have hyDiff : symplecticAdjoint (Y - Y₀) = y - y₀ := by
    rw [pulseSharpSub, hY, hY₀]
  have hxBound : ‖x 0‖ ≤ M := by rwa [hx0, stationPulseSharpNorm]
  have hzBound : ‖z‖ ≤ M := by rwa [show z = symplecticAdjoint Z from rfl, stationPulseSharpNorm]
  obtain ⟨hyBound, hyOp, hyHS, hPrefix⟩ :=
    hStable A G hA ha hg (fun i => r i.1) k (fun i => (hr i.1).trans_le hL)
      hd hδ hk hν x z hxBound hzBound hStep
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [← stationPulseSharpNorm Y, hY]
  · rwa [← stationPulseSharpNorm (Y - Y₀), hyDiff]
  · rwa [← stationRowSolve_sharpHS (Y - Y₀), hyDiff]
  · intro n hn
    obtain ⟨hxNorm, hxOp, hxHS⟩ := hPrefix n
    have hxDiff : symplecticAdjoint (P n - Q n) = x n - x₀ n := by
      rw [pulseSharpSub, ← hx n hn, hQ]
    refine ⟨?_, ?_, ?_⟩
    · rwa [← stationPulseSharpNorm (P n), ← hx n hn]
    · rwa [← stationPulseSharpNorm (P n - Q n), hxDiff]
    · rwa [← stationRowSolve_sharpHS (P n - Q n), hxDiff]

end QG.Scalar.Measurements.Stations
