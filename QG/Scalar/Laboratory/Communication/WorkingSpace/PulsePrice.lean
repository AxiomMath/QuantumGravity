import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries

/-! Finite sums of weighted occupation matrix units on a fixed input column. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel OccupationSeries PlanePrice

set_option autoImplicit false

variable {H : Hilbert} {ι κ : Type} [Fintype κ]

/-- Apply the pulse's target matrix units and the common displacement to
one input occupation column. -/
def pulseColumn (D : Columns H (ι → ℕ)) (a : κ → ι → ℕ) (z : κ → ℂ)
    (W : Unitary H H) (v : H.E) (b : ι → ℕ) : H.E :=
  ∑ k, z k • W (matrixUnit D (a k) b v)

variable [Fintype ι]

/-- The absolute sum of the pulse coefficients with their target weights. -/
def pulseWeight (a : κ → ι → ℕ) (z : κ → ℂ) (d : ℕ) : ℝ :=
  ∑ k, ‖z k‖ * wt (a k) ^ d

/-- The pulse graph price on every input column retains its occupation decay. -/
theorem pulseColumn_graphBound {E : Spectrum H} {D : Columns H (ι → ℕ)}
    {m d : ℕ} {R C B : ℝ} {u v : H.E} (a : κ → ι → ℕ) (z : κ → ℂ)
    (W : Unitary H H) (hW : RowPrice E m m R (unitaryOp W))
    (hC : 0 ≤ C) (hUnits : UnitPrices E D m d C)
    (hu : E.graphBound m u B) (hDamp : Damped D d v u) (b : ι → ℕ) :
    E.graphBound m (pulseColumn D a z W v b) (pulseWeight a z d * R * C * B * decay b) := by
  unfold pulseColumn pulseWeight
  have hTerm (k : κ) := term_price hC hUnits hu hDamp
    (le_mul_of_one_le_right (wt_pos (a k)).le (wt_ge_one b))
  have hSum := bound_sum (E := E) (m := m) Finset.univ
    (fun k => z k • W (matrixUnit D (a k) b v))
    (fun k => ‖z k‖ * (R * (wt (a k) ^ d * (C * B) * decay b)))
    (fun k _ => bound_smul (z k) (hW (hTerm k)))
  convert hSum using 1
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

end QG.Scalar.Measurements.Laboratory
