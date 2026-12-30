import QG.Canonical.Scattering
import Mathlib.MeasureTheory.Group.Prod

/-! Spatial total and polar coordinates for two ordered momenta. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem finTwoArrow_symm_eq (z : Space3 × Space3) :
    MeasurableEquiv.finTwoArrow.symm z = ![z.1, z.2] := by
  funext i
  fin_cases i <;> rfl

/-- Lebesgue measure on two momenta in coordinates given by the first momentum
and the spatial total. -/
theorem lintegral_pair_spatial_total {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂volume) =
      ∫⁻ v : Space3, ∫⁻ x : Space3, F ![x, v - x] ∂volume ∂volume := by
  let e : Shell 2 ≃ᵐ Space3 × Space3 := MeasurableEquiv.finTwoArrow
  let μ := (volume : Measure Space3).prod (volume : Measure Space3)
  have he : MeasurePreserving e volume μ :=
    volume_preserving_finTwoArrow Space3
  have hs : MeasurePreserving (fun z : Space3 × Space3 => (z.1, z.2 - z.1)) μ μ := by
    simpa only [sub_eq_add_neg, add_comm] using
      (measurePreserving_prod_neg_add (volume : Measure Space3) (volume : Measure Space3))
  let G := fun z : Space3 × Space3 => F (e.symm z)
  have hG : Measurable G := hF.comp e.symm.measurable
  calc
    (∫⁻ p, F p ∂volume) = ∫⁻ z, G z ∂μ :=
      ((he.symm e).lintegral_comp_emb e.symm.measurableEmbedding F).symm
    _ = ∫⁻ z : Space3 × Space3, G (z.1, z.2 - z.1) ∂μ :=
      (hs.lintegral_comp hG).symm
    _ = _ := by
      have hGS : Measurable (fun z : Space3 × Space3 => G (z.1, z.2 - z.1)) :=
        hG.comp hs.measurable
      unfold μ
      rw [lintegral_prod_symm' _ hGS]
      simp only [G, e, finTwoArrow_symm_eq]

/-- Polar coordinates for nonnegative measurable functions on one momentum. -/
theorem lintegral_momentum_polar {f : Space3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂volume) =
      ∫⁻ n : Angle, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2) * f (r • n.val) ∂volume ∂solid := by
  let e := (homeomorphUnitSphereProd Space3).toMeasurableEquiv
  have he := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  rw [hd] at he
  let g := fun z : Angle × Ioi (0 : ℝ) => f (z.2.val • z.1.val)
  have hg : Measurable g :=
    hf.comp ((measurable_snd.subtype_val).smul (measurable_fst.subtype_val))
  calc
    (∫⁻ x, f x ∂volume) =
        ∫⁻ x : ({(0 : Space3)}ᶜ : Set Space3), f x.val ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ z, g z ∂solid.prod (Measure.volumeIoiPow 2) :=
      ((he.symm e).lintegral_comp_emb e.symm.measurableEmbedding (fun x => f x.val)).symm
    _ = _ := by
      rw [lintegral_prod _ hg.aemeasurable]
      refine lintegral_congr fun n => ?_
      unfold Measure.volumeIoiPow
      have hweight : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const 2)
      have hslice : Measurable (fun r : Ioi (0 : ℝ) => g (n, r)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_withDensity_eq_lintegral_mul _ hweight hslice]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ 2) * f (r • n.val))

/-- Lebesgue measure in spatial total, direction and radius for two ordered momenta. -/
theorem lintegral_pair_polar {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂volume) =
      ∫⁻ v : Space3, ∫⁻ n : Angle, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2) * F ![r • n.val, v - r • n.val]
          ∂volume ∂solid ∂volume := by
  rw [lintegral_pair_spatial_total hF]
  refine lintegral_congr fun v => lintegral_momentum_polar ?_
  have hs : Measurable (fun x : Space3 => F (MeasurableEquiv.finTwoArrow.symm (x, v - x))) :=
    hF.comp (MeasurableEquiv.finTwoArrow.symm.measurable.comp
      (measurable_id.prodMk (measurable_const.sub measurable_id)))
  simpa only [finTwoArrow_symm_eq] using hs

end QG.Scalar.Scattering
