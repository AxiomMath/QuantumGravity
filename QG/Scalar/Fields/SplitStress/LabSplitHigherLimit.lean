import QG.Scalar.Fields.SplitStress.LabSplitHigherNormal
import QG.Scalar.Fields.SplitStress.LabSplitNormalPairCore

/-! Operator-norm limits on the third inverse free-energy graph. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private NormalSummable normal_sub from QG.Scalar.Fields.SplitStress.LabSplitNormalPairCore

set_option autoImplicit false

variable {H : Hilbert} {d e : ℕ}

/-- Removal-weighted L² convergence gives operator-norm convergence on the
third inverse free-energy graph, with the exact normal forms at every stage
and at the limit. -/
theorem labSplitHigherNormal_energy_tendsto (S : Sectors H) {h : ℝ}
    (hh : 0 < h) (hde : d + e ≤ 4) :
    ∃ C ≥ (0 : ℝ), ∀ (K : ℕ → Modes d × Modes e → ℂ) (L : Modes d × Modes e → ℂ) {B : ℝ},
      ∀ (hn : ∀ n, MemLp (costly 0 (K n)) 2 ((dm d).prod (dm e)))
        (hf : MemLp (costly 0 L) 2 ((dm d).prod (dm e))),
        Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) →
        (∀ n, ‖(hn n).toLp _‖ ≤ B) →
        ∃ (W : ℕ → Op H) (T : Op H), Tendsto W atTop (𝓝 T) ∧
          (∀ n, ‖W n‖ ≤ C * B) ∧
          (∀ n v w, ⟪v,W n w⟫_ℂ = normal S (K n) v (graphInverse (S.fock h).energy 3 w)) ∧
          (∀ v w, ⟪v,T w⟫_ℂ = normal S L v (graphInverse (S.fock h).energy 3 w)) := by
  obtain ⟨C, hC, hLift⟩ := labSplitHigherNormal_energy S hh hde
  refine ⟨C, hC, ?_⟩
  intro K L B hn hf ht hB
  choose W hW hEntry using fun n => hLift (hn n)
  obtain ⟨T, _, hEntryL⟩ := hLift hf
  have hSummable {F : Modes d × Modes e → ℂ} (hF : MemLp (costly 0 F) 2 ((dm d).prod (dm e))) :
      NormalSummable S (graphInverse (S.fock h).energy 3) F := by
    intro v w
    obtain ⟨hInt, hSum⟩ := labSplitHigherNormal_energy_integrable_summable S hh hde hF v w
    exact ⟨hInt, hSum.of_norm⟩
  have hErr (n : ℕ) : ‖W n - T‖ ≤ C * ‖(hn n).toLp _ - hf.toLp _‖ := by
    have hWeight : costly 0 (K n - L) = costly 0 (K n) - costly 0 L := by
      funext p
      simp only [costly, Pi.sub_apply, sub_mul]
    have hDiff : MemLp (costly 0 (K n - L)) 2 ((dm d).prod (dm e)) := by
      rw [hWeight]
      exact (hn n).sub hf
    obtain ⟨D, hD, hEntryD⟩ := hLift hDiff
    have hOp : W n - T = D := by
      ext w
      apply ext_inner_left ℂ
      intro v
      rw [sub_apply, inner_sub_right, hEntry, hEntryL, hEntryD,
        normal_sub S (hSummable (hn n)) (hSummable hf)]
    have hRepr : hDiff.toLp _ = (hn n).toLp _ - hf.toLp _ :=
      (hDiff.toLp_congr ((hn n).sub hf) (ae_of_all _ (congrFun hWeight))).trans
        (MemLp.toLp_sub (hn n) hf)
    rw [hOp, ← hRepr]
    exact hD
  refine ⟨W, T, ?_, fun n => (hW n).trans (mul_le_mul_of_nonneg_left (hB n) hC), hEntry, hEntryL⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul C
  have hBound : Tendsto (fun n => C * ‖(hn n).toLp _ - hf.toLp _‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm, mul_zero] using hd
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_eq_norm _ _).trans_le (hErr n)) hBound

end QG.Scalar.Fields
