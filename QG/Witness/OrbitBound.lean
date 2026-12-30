import QG.Witness.WordBounds

/-! A uniform increment estimate on the maximal Stone domain.
For waits the frequency is scaled by the fixed positive ℏ. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs Recognition

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {x y : H.E}

theorem orbitStep (B : Spectrum H) {U : ℝ → Unitary H H}
    (hu : ∀ t v, U t v = B.bounded (wave t) v)
    (h : Graph B.operator x y) (t : ℝ) :
    dist (U t x) x ≤ |t| * ‖y‖ := by
  by_cases ht : t = 0
  · rw [ht,hu,waveZero,boundedOne,dist_self,abs_zero,zero_mul]
  let _ := B.finite x
  have hf := (multMem B freqMeas x).mp h.choose
  have hq := bbLp (B.law x) (quotientBB t)
  have he : ‖t⁻¹ • (U t x - x)‖ ≤ ‖y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [quotientVector B hu,((fromSpectral B).repr x).norm hq,graphNorm B freqMeas h]
    exact integral_mono (sqInt hq) (sqInt hf) fun e =>
      pow_le_pow_left₀ (norm_nonneg _) (quotientBound t e) _
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ht)] at he
  exact (dist_eq_norm _ _).trans_le he

theorem kickStep {f : Label} (h : Graph (D.field f).operator x y) (t : ℝ) :
    dist (D.S.act (.disp (t • f)) x) x ≤ |t| * ‖y‖ :=
  orbitStep _ (U := fun r => D.S.act (.disp (r • f))) (D.stone f).1 h t

theorem waitStep (h : Graph D.energy.operator x y) (s t : ℝ) :
    dist (D.S.act (.wait s) x) (D.S.act (.wait t) x) ≤ |s-t| * (‖y‖ / hbar) := by
  let U (r : ℝ) := D.S.act (.wait (-r * hbar))
  have hu (r : ℝ) (v : H.E) : U r v = D.energy.bounded (wave r) v := by
    rw [waveForward D.S.hbar_pos]
    exact D.wait _ _
  have he := orbitStep _ hu h (-(s-t)/hbar)
  have ha : -(-(s-t)/hbar)*hbar = s-t := by
    rw [neg_div,neg_neg,div_mul_cancel₀ _ D.S.hbar_pos.ne']
  rw [show U (-(s-t)/hbar) = D.S.act (.wait (s-t)) from congrArg
    (fun r => D.S.act (.wait r)) ha,abs_div,abs_neg,abs_of_pos D.S.hbar_pos,
    div_mul_eq_mul_div,mul_div_assoc] at he
  rw [show D.S.act (.wait s) x = D.S.act (.wait t) (D.S.act (.wait (s-t)) x) by
    rw [D.S.wait_add,show t + (s-t) = s from by abel],LinearIsometryEquiv.dist_map]
  exact he

end QG.Witness
