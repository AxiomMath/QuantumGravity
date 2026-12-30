import QG.Scalar.Geometry.Dirichlet.StationaryRateJets

/-! Strong spatial jets of the auxiliary multipliers from their translation orbit. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private scalarSpatialJets from QG.Scalar.Geometry.Dirichlet.AuxSpatialJets
open private partial_jet from QG.Scalar.Geometry.Dirichlet.StationaryRateJets

/-- Translation smoothness in the completed auxiliary norm puts every
derivative of the realized slot in the same order-two Dirichlet space. Its
values and ordered derivatives are bounded, while every positive-order
derivative is square integrable with respect to spatial Lebesgue measure. -/
theorem spatialJets_realizeAux_of_translation {a : Auxiliary 2}
    (h : ContDiff ℝ ∞ (fun x : Space3 => auxShift x a)) (i : AuxiliarySlot) :
    (∀ s, SpatialLpJets ∞ s (auxiliarySlot (realizeAux a) i)) ∧
      ∀ j s, SpatialLpJets 2 s (partialD (auxiliarySlot (realizeAux a) i) j) := by
  let b := slot i a
  let f := auxiliarySlot (realizeAux a) i
  have hf : (fun x => scalarValue x b) = f := (auxiliarySlot_realizeAux a i).symm
  have hb : ContDiff ℝ ∞ (fun x : Space3 => scalarShift x b) := by
    have he : (fun x : Space3 => scalarShift x b) = (slot i) ∘ (fun x => auxShift x a) :=
      funext fun x => (slot_shift x i a).symm
    rw [he]
    exact (slot i).contDiff.comp h
  have hval : ContDiff ℝ ∞ f := by
    have he : f = (scalarValue 0) ∘ (fun x : Space3 => scalarShift x b) := by
      funext x
      exact (congrFun hf x).symm.trans (by simp only [Function.comp_apply, scalarValue_shift, zero_add])
    rw [he]
    exact (scalarValue 0).contDiff.comp hb
  have hs (l : List Axis) : ∃ v : ScalarCompletion 2, (fun x => scalarValue x v) = spatialDerivative f l := by
    obtain ⟨v, _, hv⟩ := scalarSpatialJets hb l
    exact ⟨v, hf ▸ hv⟩
  constructor
  · intro s
    refine ⟨fun _ => hval.of_le (by simp), fun l _ => ?_⟩
    obtain ⟨v, hv⟩ := hs l
    rw [← hv]
    let F := scalarDerivativeBCF [] (by simp) v
    exact memLp_top_of_bound F.continuous.aestronglyMeasurable ‖F‖
      (.of_forall F.norm_coe_le_norm)
  · intro j s
    apply partial_jet (fun _ => hval.of_le (by simp)) j s
    intro l hn
    cases l with
    | nil => exact (hn rfl).elim
    | cons k l =>
      obtain ⟨v, hv⟩ := hs l
      change MemLp (partialD (spatialDerivative f l) k) 2 volume
      rw [← hv]
      exact (Lp.memLp (rateValue (gradientRate k v))).ae_eq (gradientRate_ae k v)

end QG.Scalar.Fields
