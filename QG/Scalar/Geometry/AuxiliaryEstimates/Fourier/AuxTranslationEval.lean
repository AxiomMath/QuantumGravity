import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity

/-! Evaluation of a translated low-order graph gives the physical field. -/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem graphDensity_modeNorm_le {Q : ℝ} (s : ℕ) (z : ModeGraph Q) :
    modeSourceNorm s 1 (graphDensity s z) ≤ 7 * ‖z‖ₑ := by
  refine le_trans ?_ (auxModeCost_graphDensity_le s z)
  unfold modeSourceNorm auxModeCost
  exact ENNReal.tsum_le_tsum fun _ => le_add_of_nonneg_right bot_le

private theorem graphDensity_modeNorm_lt_top {Q : ℝ} (s : ℕ) (z : ModeGraph Q) :
    modeSourceNorm s 1 (graphDensity s z) < ∞ :=
  (graphDensity_modeNorm_le s z).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)

set_option maxHeartbeats 500000 in
private theorem evalModeGraph_add {Q : ℝ} (s : ℕ) (t : ℝ) (x : Space3) (z w : ModeGraph Q) :
    evalMode Q (graphDensity s (z + w)) t x =
      evalMode Q (graphDensity s z) t x + evalMode Q (graphDensity s w) t x := by
  have he (l : ℤ) : graphDensity s (z + w) l =ᵐ[volume]
      (graphDensity s z + graphDensity s w) l := by
    filter_upwards [Lp.coeFn_add (z.val.1 l) (w.val.1 l)] with k hk
    change ((auxModeWeight s l k : ℂ)⁻¹) * (z.val.1 l + w.val.1 l) k = _
    rw [hk, Pi.add_apply, mul_add]
    rfl
  let u : Fin 2 → ModeDensity := ![graphDensity s z, graphDensity s w]
  have hu (j : Fin 2) : modeSourceNorm s 1 (u j) < ∞ := by
    fin_cases j
    · exact graphDensity_modeNorm_lt_top s z
    · exact graphDensity_modeNorm_lt_top s w
  have huM (j : Fin 2) (l : ℤ) : AEStronglyMeasurable (u j l) volume := by
    fin_cases j
    · exact graphDensity_aestronglyMeasurable s z l
    · exact graphDensity_aestronglyMeasurable s w l
  rw [evalMode_congr_ae Q t x he]
  simpa only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    evalMode_sum (s := s) u Q t x huM hu

private theorem evalModeGraph_smul {Q : ℝ} (s : ℕ) (t : ℝ) (x : Space3) (z : ModeGraph Q) (c : ℂ) :
    evalMode Q (graphDensity s (c • z)) t x = c * evalMode Q (graphDensity s z) t x := by
  have he (l : ℤ) : graphDensity s (c • z) l =ᵐ[volume]
      fun k => c * graphDensity s z l k := by
    filter_upwards [Lp.coeFn_smul c (z.val.1 l)] with k hk
    change ((auxModeWeight s l k : ℂ)⁻¹) * (c • z.val.1 l) k = _
    rw [hk, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rfl
  exact (evalMode_congr_ae Q t x he).trans (evalMode_const_mul Q t x c _)

set_option maxHeartbeats 650000 in
private theorem evalModeGraph_norm_le {Q : ℝ} (s : ℕ) (t : ℝ) (x : Space3) (z : ModeGraph Q) :
    ‖evalMode Q (graphDensity s z) t x‖ ≤ ‖(auxFourierNormalization : ℂ)‖ * 7 * ‖z‖ := by
  have h : ‖evalMode Q (graphDensity s z) t x‖ₑ ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ * (7 * ‖z‖ₑ) :=
    (evalMode_enorm_le (s := s) Q t x (graphDensity_aestronglyMeasurable s z)).trans
      (mul_le_mul_right (graphDensity_modeNorm_le s z) _)
  have hf : ‖(auxFourierNormalization : ℂ)‖ₑ * (7 * ‖z‖ₑ) < ∞ :=
    ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)
  simpa only [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofNat, ← mul_assoc] using
    ENNReal.toReal_mono hf.ne h

/-- Point evaluation is a bounded linear functional even at a fixed low graph order. -/
def evalModeGraphCLM {Q : ℝ} (s : ℕ) (t : ℝ) (x : Space3) : ModeGraph Q →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z => evalMode Q (graphDensity s z) t x
      map_add' := evalModeGraph_add s t x
      map_smul' := fun c z => evalModeGraph_smul s t x z c }
    (‖(auxFourierNormalization : ℂ)‖ * 7) (evalModeGraph_norm_le s t x)

theorem evalModeGraphCLM_apply {Q : ℝ} (s : ℕ) (t : ℝ) (x : Space3) (z : ModeGraph Q) :
    evalModeGraphCLM s t x z = evalMode Q (graphDensity s z) t x := rfl

private theorem evalMode_translate_physical (Q t : ℝ) (x : Space3) (b : ModeDensity) :
    evalMode Q (fun l k => cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ) * b l k) t 0 =
      evalMode Q b t x := by
  unfold evalMode
  congr 1
  apply tsum_congr
  intro l
  unfold auxFourierMode
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  change cis ((l : ℝ) * (t + Q * (0 : Space3) 2) + ⟪k,0⟫_ℝ) *
      (cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ) * b l k) = _
  have hcis (u v : ℝ) : cis (u + v) = cis u * cis v := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [← mul_assoc, ← hcis]
  congr 2
  simp only [PiLp.zero_apply, mul_zero, add_zero, inner_zero_right, mul_add, add_assoc]

set_option maxHeartbeats 600000 in
/-- Smooth dependence of a spatially translated graph, in its original norm,
implies smoothness of the reconstructed physical slot at fixed phase. -/
theorem reconstructedAux_contDiff_of_translatedGraph {Q t : ℝ} {s n : ℕ}
    (z : AuxiliaryModeGraph Q) (j : AuxiliarySlot) (Z : Space3 → ModeGraph Q)
    (hZ : ContDiff ℝ n Z)
    (hphase : ∀ x l, graphDensity s (Z x) l =ᵐ[volume] fun k =>
      cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ) * graphDensity s (z j) l k) :
    ContDiff ℝ n (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j) := by
  let E := Complex.reCLM.comp ((evalModeGraphCLM (Q := Q) s t 0).restrictScalars ℝ)
  have he : E ∘ Z = auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j := by
    funext x
    rw [reconstructedAux_slot_evalMode]
    change (evalModeGraphCLM s t 0 (Z x)).re = _
    rw [evalModeGraphCLM_apply, evalMode_congr_ae Q t 0 (hphase x), evalMode_translate_physical]
  rw [← he]
  exact E.contDiff.comp hZ

end QG.Scalar.Geometry.AuxiliaryPrice
