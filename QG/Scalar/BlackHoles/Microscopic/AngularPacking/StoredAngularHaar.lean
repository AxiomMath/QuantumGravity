import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularAction
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularPull
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMeasureTransport

/-! A normalized rotation-invariant Cartesian envelope induces the original
proper-frame Haar probability on the recovered orientation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.ScalarModel.BH hiding corrected
open QG.Canonical.BindingRanges
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix Topology

namespace QG.Scalar.Microscopic.StoredAngularHaar

open StoredPolygonCoordinates StoredAngularFrame StoredAngularPull StoredAngularAction
open private axes_measurable from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame

open private vacancyAxes from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private corrected positiveAxes from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFrame
open private partnerSpinFrame_closed from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar

variable {n : ℕ} {s : IdleLaw.Setting} {μ : Measure Mat3}

theorem shape_measurable : Measurable (shape : Shell n → Shell n) := by
  unfold shape
  have h : Measurable (centred : Shell n → Shell n) :=
    StoredPartnerRegularity.contDiff_centred.continuous.measurable
  exact (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp h).norm).inv.smul h

theorem frame_measurable {W : Fin 3 → ℝ → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i)) :
    Measurable (StoredAngularFrame.frame W : Shell n → Mat3) := by
  classical
  let sel : Shell n → Fin 3 → Space3 := selected W
  have hselect : Measurable sel := (selected_smooth (n := n) hW).continuous.measurable
  have ho : Measurable (orientation W : Shell n → ℝ) := (orientation_smooth hW).continuous.measurable
  have hset : MeasurableSet {k : Shell n | orientation W k < 0} :=
    measurableSet_lt ho measurable_const
  have hc (i : Fin 3) : Measurable (fun k : Shell n => corrected W k i) := by
    have hi : Measurable (fun k : Shell n => sel k i) := (measurable_pi_apply i).comp hselect
    have h : Measurable (fun k : Shell n => if orientation W k < 0 then -sel k i else sel k i) :=
      Measurable.ite hset hi.neg hi
    convert h using 1
    funext k
    unfold corrected
    split <;> simp_all [sel]
  have haxes : Measurable (fun k : Shell n => positiveAxes (corrected W k)) := by
    change Measurable ((fun p : Space3 × Space3 => vacancyAxes p.1 p.2) ∘
      fun k : Shell n => (corrected W k 0, corrected W k 1))
    exact axes_measurable.comp ((hc 0).prodMk (hc 1))
  apply Matrix.measurable_iff.mpr
  intro i j
  change Measurable (fun k : Shell n => positiveAxes (corrected W k) j i)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp ((measurable_pi_apply j).comp haxes)

structure Envelope (W : Fin 3 → ℝ → ℝ) (n : ℕ) where
  fn : Shell n → ℂ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn
  rotate : ∀ {G : Mat3}, spinFrame G → ∀ k, fn (spun G k) = fn k
  even : Function.Even fn
  oriented : ∀ k ∈ tsupport fn, orientation W (shape k) ≠ 0
  unit : (∫ k, ‖fn k‖^2) = 1

variable {W : Fin 3 → ℝ → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i)) (U : Envelope W n)

private def weight (k : Shell n) : NNReal := ‖U.fn k‖₊^2

private theorem weight_measurable : Measurable (weight U) := (U.smooth.continuous.nnnorm.pow 2).measurable

private def weightedMeasure : Measure (Shell n) := volume.withDensity (fun k => (weight U k : ℝ≥0∞))

private theorem carrier_unit : IsProbabilityMeasure (weightedMeasure U) := by
  constructor
  change (volume.withDensity (fun k : Shell n => (weight U k : ℝ≥0∞))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let q (k : Shell n) := ‖U.fn k‖^2
  have hq : HasCompactSupport q := by
    apply HasCompactSupport.intro U.compact
    intro k hk
    have hzero : U.fn k = 0 := not_not.mp (fun h => hk (subset_tsupport _ h))
    simp only [q, hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hi : Integrable q volume := (U.smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport hq
  have hm (k : Shell n) : (↑(weight U k) : ℝ≥0∞) = ENNReal.ofReal (‖U.fn k‖^2) := by
    exact (ENNReal.ofReal_coe_nnreal (p := weight U k)).symm
  simp_rw [hm]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _)), U.unit, ENNReal.ofReal_one]

private theorem carrier_oriented : ∀ᵐ k ∂weightedMeasure U, spinFrame (StoredAngularFrame.frame W (shape k)) := by
  rw [weightedMeasure, ae_withDensity_iff (weight_measurable U).coe_nnreal_ennreal]
  filter_upwards with k hk
  have h : U.fn k ≠ 0 := by
    intro hz
    exact hk (by simp [weight, hz])
  exact frame_proper (U.oriented k (subset_tsupport _ h))

private theorem carrier_rotate {G : Mat3} (hG : spinFrame G) :
    MeasurePreserving (spun G) (weightedMeasure U) (weightedMeasure U) := by
  have h := (measurePreserving_spun (n := n) hG)
  refine ⟨h.measurable, ?_⟩
  have hw : (fun k => (weight U k : ℝ≥0∞)) ∘ spun G = fun k => (weight U k : ℝ≥0∞) := by
    funext k
    simp only [Function.comp_apply, weight, U.rotate hG k]
  have hm := PhysicalPolygonMeasureTransport.map_withDensity_pullback h
    (weight_measurable U).coe_nnreal_ennreal
  rw [hw] at hm
  exact hm

include hW

/-- Haar follows from left invariance of the physical Cartesian measure.
No product disintegration over the other coordinates is required. -/
theorem frame_law (hμ : uniformFrames μ) :
    Measure.map (fun k => StoredAngularFrame.frame W (shape k)) (weightedMeasure U) = μ := by
  let p : Shell n → Mat3 := fun k => StoredAngularFrame.frame W (shape k)
  have hp : Measurable p := (frame_measurable hW).comp shape_measurable
  let ν := Measure.map p (weightedMeasure U)
  have hν : uniformFrames ν := by
    let := carrier_unit U
    refine ⟨⟨by rw [show ν = Measure.map p (weightedMeasure U) from rfl, Measure.map_apply hp MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_, ?_⟩
    · exact (ae_map_iff hp.aemeasurable partnerSpinFrame_closed.measurableSet).mpr (carrier_oriented U)
    · intro G hG
      rw [show ν = Measure.map p (weightedMeasure U) from rfl, Measure.map_map (measurable_const_mul G) hp]
      have hr := carrier_rotate U hG
      have he : (G * ·) ∘ p = p ∘ spun G := by
        funext k
        simp only [Function.comp_apply, p, shape_spun hG, frame_rotate W (shape k) hG]
      rw [he, ← Measure.map_map hp hr.measurable, hr.map_eq]
  exact (partnerUniformFrames_eq_map hν).trans (partnerUniformFrames_eq_map hμ).symm

/-- Common weighted Gram on the recovered matrix, with one normalized
envelope independent of the angular dimension. -/
theorem basis_gram (hμ : uniformFrames μ) (D : PartnerFrame.Data s μ) (i j : Fin D.n) :
    (∫ k, (‖U.fn k‖^2 : ℂ) * (conj (D.basis i (StoredAngularFrame.frame W (shape k))) *
      D.basis j (StoredAngularFrame.frame W (shape k)))) = if i = j then 1 else 0 := by
  let F (G : Mat3) := conj (D.basis i G) * D.basis j G
  have hF : Measurable F := Complex.continuous_conj.measurable.comp (degree_measurable (D.angular i)) |>.mul
    (degree_measurable (D.angular j))
  change (∫ k, (‖U.fn k‖^2 : ℂ) * F (StoredAngularFrame.frame W (shape k))) = _
  have h := integral_map ((frame_measurable hW).comp (shape_measurable (n := n))).aemeasurable
    (μ := weightedMeasure U) (f := F) hF.aestronglyMeasurable
  change (∫ y, F y ∂Measure.map (fun k => StoredAngularFrame.frame W (shape k)) (weightedMeasure U)) =
    (∫ k, F (StoredAngularFrame.frame W (shape k)) ∂weightedMeasure U) at h
  rw [frame_law hW U hμ] at h
  rw [← D.orthogonal i j]
  refine Eq.trans ?_ h.symm
  rw [weightedMeasure, integral_withDensity_eq_integral_smul (weight_measurable U)]
  apply integral_congr_ae
  filter_upwards with k
  change (‖U.fn k‖^2 : ℂ) * F (StoredAngularFrame.frame W (shape k)) =
    ((weight U k : NNReal) : ℝ) • F (StoredAngularFrame.frame W (shape k))
  simp only [weight, NNReal.coe_pow, coe_nnnorm, Complex.real_smul, Complex.ofReal_pow]

end QG.Scalar.Microscopic.StoredAngularHaar
