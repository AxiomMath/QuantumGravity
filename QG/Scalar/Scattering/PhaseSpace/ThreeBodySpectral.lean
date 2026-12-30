import QG.Scalar.Scattering.PhaseSpace.ThreeBodyCoordinates
import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure

/-! The invariant three-body fibre with one leg kept separate. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

set_option maxHeartbeats 600000 in
/-- At fixed full total, the three-body fibre integrates the distinguished leg
against its one-leg spectral measure and the other two against their boosted
rest-sphere measure. The original pair is restricted to future timelike total. -/
theorem lintegral_threeBody_pairTimelike {F : Shell 2 × Space3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k : Space3, ∫⁻ p in pairTimelike,
      ENNReal.ofReal ((2 * Real.pi)^4 * onShell p * legMeasure k) * F (p, k)) =
      ∫⁻ P : Four, ∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k) * F (boostedRestPair (P - nullVec k) n, k) ∂phaseTwo := by
  have hleg : Measurable (fun k : Space3 => ENNReal.ofReal (legMeasure k)) := by
    unfold legMeasure
    fun_prop
  let W (k : Space3) (p : Shell 2) := ENNReal.ofReal (legMeasure k) * F (p, k)
  have hW (k : Space3) : Measurable (W k) :=
    (measurable_const (a := ENNReal.ofReal (legMeasure k))).mul
      (hF.comp (measurable_id.prodMk measurable_const))
  let J (P : Four) (k : Space3) := ∫⁻ n : Angle, W k (boostedRestPair P n) ∂phaseTwo
  have hJ : Measurable (Function.uncurry J) := by
    have : SFinite phaseTwo := by
      unfold phaseTwo solid
      infer_instance
    have hargs : Measurable (fun z : (Four × Space3) × Angle => (z.1.1, z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have hk : Measurable (fun z : (Four × Space3) × Angle => z.1.2) := measurable_fst.snd
    have hpair := measurable_boostedRestPair.comp hargs
    have hlegs := hpair.prodMk hk
    have h := (hleg.comp hk).mul (hF.comp hlegs)
    exact h.lintegral_prod_right' (ν := phaseTwo)
  calc
    _ = ∫⁻ k : Space3, ∫⁻ p in pairTimelike,
        ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) * W k p := by
      refine lintegral_congr (μ := (volume : Measure Space3)) fun k => ?_
      refine lintegral_congr fun p => ?_
      have hnon : 0 ≤ legMeasure k := by unfold legMeasure; positivity
      rw [mul_comm _ (legMeasure k), ENNReal.ofReal_mul hnon]
      dsimp only [W]
      ac_rfl
    _ = ∫⁻ k : Space3, ∫⁻ v : Space3, ∫⁻ E in Ioi ‖v‖, J (E, v) k :=
      lintegral_congr fun k => lintegral_pair_timelike_rest (hW k)
    _ = _ := lintegral_threeBody_total_coordinates hJ

end QG.Scalar.Scattering
