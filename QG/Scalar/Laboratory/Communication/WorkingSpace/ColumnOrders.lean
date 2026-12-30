import QG.Scalar.Laboratory.Communication.Controllers.CoveredFrames
import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalSpectrum
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowOrders

/-! Real graph orders and larger comparison budgets on the same columns. -/

noncomputable section

open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H}
  {v : ℕ → x.H.E} {B C : ℝ≥0∞} {p q : ℝ}

/-- Lower the order of every graph column at the same square-sum price. -/
theorem ColumnGraph.lower (h : ColumnGraph x S q v B) (hpq : p ≤ q) :
    ColumnGraph x S p v B := by
  obtain ⟨z, hGraph, hPrice⟩ := h
  have hE : (S.jointEnergy c.hbar 1).nonnegative :=
    S.joint_nonnegative c.quantum zero_le_one
  choose y hy hNorm using fun i => powerMono hE hpq (hGraph i)
  refine ⟨y, hy, le_trans ?_ hPrice⟩
  exact ENNReal.tsum_le_tsum fun i =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2)

/-- A larger square-sum budget preserves the graph witnesses. -/
theorem ColumnGraph.enlarge (h : ColumnGraph x S p v B) (hBC : B ≤ C) :
    ColumnGraph x S p v C := by
  obtain ⟨y, hy, hPrice⟩ := h
  exact ⟨y, hy, hPrice.trans hBC⟩

/-- A row bounded on the physical spectrum carries every column, with its
operator graph price squared in the total budget. -/
theorem ColumnGraph.rowPrice {m k : ℕ} {P : ℝ} {W : Op x.H}
    (h : ColumnGraph x S k v B) (hRow : RowPrice (physicalSpectrum x S) k m P W) :
    ColumnGraph x S m (fun i => W (v i)) (ENNReal.ofReal (P^2) * B) := by
  obtain ⟨z, hz, hPrice⟩ := h
  have hOut (i : ℕ) : (S.jointEnergy c.hbar 1).graphBound m (x.J.symm (W (v i))) (P * ‖z i‖) :=
    (physicalSpectrum_graphBound_iff x S m _ _).mp
      (hRow ((physicalSpectrum_graphBound_iff x S k _ _).mpr ⟨z i, hz i, le_rfl⟩))
  choose y hy hNorm using hOut
  refine ⟨y, hy, le_trans ?_ (mul_le_mul_right hPrice _)⟩
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2)

/-- On the stage polynomial budgets the row increases the budget exponent
by twice its norm-price exponent. -/
theorem ColumnGraph.rowPrice_polynomial {m k j D n : ℕ} {W : Op x.H}
    (h : ColumnGraph x S k v (ENNReal.ofReal ((j : ℝ)^D)))
    (hRow : RowPrice (physicalSpectrum x S) k m ((j : ℝ)^n) W) :
    ColumnGraph x S m (fun i => W (v i)) (ENNReal.ofReal ((j : ℝ)^(2*n+D))) := by
  convert h.rowPrice hRow using 1
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← pow_mul, ← pow_add, mul_comm n 2]

variable {w : Field x} {ι I : Type} {A : OscFrame w ι} {j M N : ℕ} {ε a : ℝ}
  {U : Canonical.Timing.StockBand A j ε} {L' : Labels x j} {P : Op x.H}
  {u : ℕ → Forty → x.H.E} {τ : I → State x.H} {V : Set (Op x.H)}

theorem rapidCost_antitone (hj : 1 ≤ j) (hNM : N ≤ M) :
    rapidCost j M ≤ rapidCost j N := by
  apply ENNReal.ofReal_le_ofReal
  exact zpow_le_zpow_right₀ (by exact_mod_cast hj) (by omega)

theorem FrameEstimate.enlarge (h : FrameEstimate L' P u B) (hBC : B ≤ C) :
    FrameEstimate L' P u C :=
  ⟨h.finite, h.mass, fun b hb => (h.exit b hb).trans hBC, h.miss⟩

theorem FrameEstimate.lower (h : FrameEstimate L' P u (rapidCost j M))
    (hj : 1 ≤ j) (hNM : N ≤ M) : FrameEstimate L' P u (rapidCost j N) :=
  h.enlarge (rapidCost_antitone hj hNM)

theorem CoveredFrames.lower (h : CoveredFrames U M τ V) (hj : 1 ≤ j) (hNM : N ≤ M) :
    CoveredFrames U N τ V :=
  fun k Q hQ t ht a ha => (h k Q hQ t ht a ha).lower hj hNM

theorem ColumnComparison.enlarge (h : ColumnComparison U a v u B) (hBC : B ≤ C) :
    ColumnComparison U a v u C :=
  fun b hb => (h b hb).trans hBC

theorem ColumnComparison.lower (h : ColumnComparison U a v u (rapidCost j M))
    (hj : 1 ≤ j) (hNM : N ≤ M) : ColumnComparison U a v u (rapidCost j N) :=
  h.enlarge (rapidCost_antitone hj hNM)

end QG.Scalar.Measurements.Laboratory
