import QG.ScalarModel.Observables
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Lebesgue integration over a coordinate box in three-dimensional Euclidean space. -/

open MeasureTheory QG.ScalarModel Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A coordinate-box integral in `Space3` equals the iterated Lebesgue integral
in coordinate order. -/
theorem stationAngularBox (g : ℝ → ℝ → ℝ → ℝ)
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2))
    (a b c d e f : ℝ) :
    (∫ p in {p : Space3 | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo c d ∧ p 2 ∈ Ioo e f},
      g (p 0) (p 1) (p 2)) =
    ∫ r in Ioo a b, ∫ z in Ioo c d, ∫ φ in Ioo e f, g r z φ := by
  let toFun := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let pair := (MeasurableEquiv.refl ℝ).prodCongr
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
  let coords : Space3 ≃ᵐ ℝ × ℝ × ℝ := toFun.trans (split.trans pair)
  have hCoords : MeasurePreserving coords :=
    (((MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have hBox : IntegrableOn (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
      (Ioo a b ×ˢ (Ioo c d ×ˢ Ioo e f)) volume :=
    (hg.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  calc
    _ = ∫ p in Ioo a b ×ˢ (Ioo c d ×ˢ Ioo e f), g p.1 p.2.1 p.2.2 :=
      hCoords.setIntegral_preimage_emb coords.measurableEmbedding
        (fun p => g p.1 p.2.1 p.2.2) (Ioo a b ×ˢ (Ioo c d ×ˢ Ioo e f))
    _ = ∫ r in Ioo a b, ∫ q in Ioo c d ×ˢ Ioo e f, g r q.1 q.2 := by
      rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
      exact setIntegral_prod _ hBox
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      have hr : Continuous (fun q : ℝ × ℝ => g r q.1 q.2) :=
        hg.comp (continuous_const.prodMk continuous_id)
      have hSection : IntegrableOn (fun q : ℝ × ℝ => g r q.1 q.2)
          (Ioo c d ×ˢ Ioo e f) volume :=
        (hr.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact setIntegral_prod _ hSection

end QG.Scalar.Measurements.Stations
