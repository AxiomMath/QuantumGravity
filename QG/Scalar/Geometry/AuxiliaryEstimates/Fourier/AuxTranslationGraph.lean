import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationEval

/-! Physical translations act by unit phase multiplication in the priced graph. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

def physicalTranslateModes (Q : ℝ) (x : Space3) (b : ModeDensity) : ModeDensity :=
  fun l k => cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ) * b l k

private theorem physicalTranslateModes_measurable (Q : ℝ) (x : Space3) {b : ModeDensity}
    (hb : ∀ l, AEStronglyMeasurable (b l) volume) (l : ℤ) :
    AEStronglyMeasurable (physicalTranslateModes Q x b l) volume := by
  apply AEStronglyMeasurable.mul _ (hb l)
  apply Continuous.aestronglyMeasurable
  unfold cis
  fun_prop

theorem physicalTranslateModes_cost (Q : ℝ) (x : Space3) (s : ℕ) {b : ModeDensity}
    (hb : ∀ l, AEStronglyMeasurable (b l) volume) :
    auxModeCost s Q (physicalTranslateModes Q x b) = auxModeCost s Q b := by
  let δ l (k : Space3) := cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ)
  have hδ l (k : Space3) : ‖δ l k‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hm := physicalTranslateModes_measurable Q x hb
  have hv (l : ℤ) : eLpNorm (weightedMode s (physicalTranslateModes Q x b) l) 1 volume =
      eLpNorm (weightedMode s b l) 1 volume := by
    refine eLpNorm_congr_norm_ae (weightedMode_measurable (hm l)) (weightedMode_measurable (hb l))
      (.of_forall fun k => ?_)
    change ‖(auxModeWeight s l k : ℂ) * (δ l k * b l k)‖ = ‖(auxModeWeight s l k : ℂ) * b l k‖
    simp only [norm_mul, hδ, one_mul]
  have hd (i : Axis) (l : ℤ) (p : ℝ≥0∞) :
      eLpNorm (graphDerivative Q s (physicalTranslateModes Q x b) i l) p volume =
        eLpNorm (graphDerivative Q s b i l) p volume := by
    have hA : Continuous (fun k => auxModeMultiplier Q i l k) := by unfold auxModeMultiplier; fun_prop
    refine eLpNorm_congr_norm_ae (hA.aestronglyMeasurable.mul (weightedMode_measurable (hm l)))
      (hA.aestronglyMeasurable.mul (weightedMode_measurable (hb l))) (.of_forall fun k => ?_)
    change ‖auxModeMultiplier Q i l k * ((auxModeWeight s l k : ℂ) * (δ l k * b l k))‖ =
      ‖auxModeMultiplier Q i l k * ((auxModeWeight s l k : ℂ) * b l k)‖
    simp only [norm_mul, hδ, one_mul]
  let f := physicalTranslateModes Q x b
  change tsum (fun l : ℤ => eLpNorm (weightedMode s f l) 1 volume + Finset.sum Finset.univ
    (fun i : Axis => eLpNorm (graphDerivative Q s f i l) 1 volume + eLpNorm (graphDerivative Q s f i l) 2 volume)) =
    tsum (fun l : ℤ => eLpNorm (weightedMode s b l) 1 volume + Finset.sum Finset.univ
    (fun i : Axis => eLpNorm (graphDerivative Q s b i l) 1 volume + eLpNorm (graphDerivative Q s b i l) 2 volume))
  exact tsum_congr fun l => by simp only [f, hv, hd]

private theorem physicalTranslateModes_graph_cost_lt_top {Q : ℝ} (s : ℕ) (x : Space3) (z : ModeGraph Q) :
    auxModeCost s Q (physicalTranslateModes Q x (graphDensity s z)) < ∞ := by
  rw [physicalTranslateModes_cost Q x s (graphDensity_aestronglyMeasurable s z)]
  exact (auxModeCost_graphDensity_le s z).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)

def physicalTranslateModeGraph {Q : ℝ} (s : ℕ) (x : Space3) (z : ModeGraph Q) : ModeGraph Q :=
  graphOfPrice (physicalTranslateModes_graph_cost_lt_top s x z)

theorem graphDensity_physicalTranslateModeGraph {Q : ℝ} (s : ℕ) (x : Space3) (z : ModeGraph Q) (l : ℤ) :
    graphDensity s (physicalTranslateModeGraph s x z) l =ᵐ[volume]
      physicalTranslateModes Q x (graphDensity s z) l :=
  graphDensity_graphOfPrice (physicalTranslateModes_graph_cost_lt_top s x z) l

end QG.Scalar.Geometry.AuxiliaryPrice
