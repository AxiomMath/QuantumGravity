import QG.Scalar.Measurements.Stations.Cells.StationCellMix
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Matrix.Mul

/-! Stacked constraints on a cell mixture and its quarter turn. -/

open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Stack the rows of `M` with the rows acting on quarter-turned coefficients. -/
def stationCellStack {ρ : Type} {n : ℕ} (M : Matrix ρ (Fin n × Bool) ℝ) :
    Matrix (ρ × Bool) (Fin n × Bool) ℝ := Matrix.of fun r i =>
  if r.2 then (if i.2 then -M r.1 (i.1, false) else M r.1 (i.1, true)) else M r.1 i

theorem stationCellStack_ker {ρ : Type} {n : ℕ}
    (M : Matrix ρ (Fin n × Bool) ℝ) (a : Fin n × Bool → ℝ)
    (h : (stationCellStack M).mulVec a = 0) :
    M.mulVec a = 0 ∧ M.mulVec (stationCellQuarter a) = 0 := by
  constructor
  · funext r
    simpa [Matrix.mulVec_apply_eq_sum, stationCellStack] using congrFun h (r, false)
  · funext r
    have hr : (stationCellStack M).mulVec a (r, true) =
        M.mulVec (stationCellQuarter a) r := by
      simp [Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type, stationCellStack,
        stationCellQuarter, neg_mul, mul_neg, add_comm]
    exact hr.symm.trans (congrFun h (r, true))

theorem stationCellStack_analytic {P ρ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {U : Set P} (M : P → Matrix ρ (Fin n × Bool) ℝ)
    (h : ∀ i j, AnalyticOnNhd ℝ (fun p => M p i j) U) :
    ∀ i j, AnalyticOnNhd ℝ (fun p => stationCellStack (M p) i j) U := by
  rintro ⟨r, b⟩ ⟨k, c⟩
  cases b
  · exact h r (k, c)
  · cases c
    · exact h r (k, true)
    · exact (h r (k, false)).neg

/-- The mixture and its quarter turn are jointly smooth in parameter and cell coordinate. -/
theorem stationCellMix_joint {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {U : Set P} (f : Fin n × Bool → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (a : P → Fin n × Bool → ℝ) (ha : ∀ i, ContDiffOn ℝ ∞ (fun p => a p i) U) :
    ContDiffOn ℝ ∞ (fun q : P × ℝ => stationCellMix f (a q.1) q.2) (U ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℝ => stationCellMix f (stationCellQuarter (a q.1)) q.2)
        (U ×ˢ Set.univ) := by
  have hMix (c : P → Fin n × Bool → ℝ) (hc : ∀ i, ContDiffOn ℝ ∞ (fun p => c p i) U) :
      ContDiffOn ℝ ∞ (fun q : P × ℝ => stationCellMix f (c q.1) q.2) (U ×ˢ Set.univ) := by
    unfold stationCellMix
    refine ContDiffOn.sum fun i _ => ?_
    have hs : Set.MapsTo (Prod.fst : P × ℝ → P) (U ×ˢ Set.univ) U := fun _ hq => hq.1
    exact ((hc i).comp contDiff_fst.contDiffOn hs).mul
      (((hf i).comp contDiff_snd).contDiffOn)
  refine ⟨hMix a ha, hMix (fun p => stationCellQuarter (a p)) ?_⟩
  rintro ⟨k, b⟩
  cases b
  · exact (ha (k, true)).neg
  · exact ha (k, false)

end QG.Scalar.Measurements.Stations
