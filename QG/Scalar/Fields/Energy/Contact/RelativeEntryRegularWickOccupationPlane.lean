import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairProfile

/-! Exact normalization of the uncut contact on a removed-momentum fibre. -/

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Recognition

open private regularRemovedFourier_eq from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier
open private regularPairPhase_measurable from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairProfile

private theorem wickRemovedFourier_pair {f g : Space3 → ℂ}
    (hf₁ : Integrable f) (hg₁ : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    (∫ b, conj (regularRemovedFourier f b) * regularRemovedFourier g b) =
      ((2 * Real.pi)^3 : ℝ) * ∫ x, conj (f x) * g x := by
  let L := Lp.fourierTransformₗᵢ Space3 ℂ
  let F := hf₂.toLp f
  let G := hg₂.toLp g
  have hL : ⟪L.symm F, L.symm G⟫_ℂ = ⟪F, G⟫_ℂ := L.symm.inner_map_map F G
  have hπ : 0 < 2 * Real.pi := by positivity
  have hNeg := Measure.measurePreserving_neg (volume : Measure Space3)
  have hQ := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (inv_ne_zero hπ.ne')).comp hNeg.quasiMeasurePreserving
  have hf := hQ.ae (QG.Geometry.fourierInv_ae_eq_Lp hf₁ hf₂)
  have hg := hQ.ae (QG.Geometry.fourierInv_ae_eq_Lp hg₁ hg₂)
  let Φ (b : Space3) := conj ((L.symm F) b) * (L.symm G) b
  calc
    _ = ∫ b, Φ ((2 * Real.pi)⁻¹ • (-b)) := by
      apply integral_congr_ae
      filter_upwards [hf, hg] with b hfb hgb
      rw [regularRemovedFourier_eq, regularRemovedFourier_eq]
      simp only [Function.comp_apply] at hfb hgb
      rw [hfb, hgb]
      rfl
    _ = ∫ b, Φ ((2 * Real.pi)⁻¹ • b) :=
      integral_neg_eq_self (fun b : Space3 => Φ ((2 * Real.pi)⁻¹ • b)) volume
    _ = ((2 * Real.pi)^3 : ℝ) • ∫ b, Φ b := by
      simpa only [finrank_euclideanSpace, Fintype.card_fin] using
        (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space3) Φ hπ.le)
    _ = _ := by
      have hΦ : (∫ b, Φ b) = ⟪L.symm F, L.symm G⟫_ℂ := by
        simp only [L2.inner_def, RCLike.inner_apply', Φ]
      rw [hΦ, hL, L2.inner_def, Complex.real_smul]
      congr 1
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with k hfk hgk
      change ⟪F k, G k⟫_ℂ = _
      rw [show F k = f k from hfk, show G k = g k from hgk, RCLike.inner_apply']

open Boson Removal

/-- The left pair has a genuine total-momentum fibre. This identity for a
frozen spectator and a spin-summed pair uses the plane measure in its
Cartesian chart, with the complete factor `(2π)^3`. -/
theorem relativeEntry_wickOccupation_removedPlane {K u : Modes 2 → ℂ}
    (hK : MemLp K 2 (dm 2)) (hu : MemLp u 2 (dm 2))
    {C : ℝ} (hC : 0 ≤ C)
    (hKrow : ∀ᵐ P ∂volume, MemLp (fun z => K (regularPairChart (P, z))) 2
      regularPairFibreMeasure ∧
      (∫ z, ‖K (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2)
    {g : Space3 → ℂ} (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume) :
    (∫ b, conj (regularPairPosition K u b) * regularRemovedFourier g b) =
      ((2 * Real.pi)^3 : ℝ) *
        ∫ p : Space3 × RegularPairFibre,
          conj (K (regularPairChart p) * u (regularPairChart p)) * g p.1
          ∂volume.prod regularPairFibreMeasure := by
  let K' : Space3 × RegularPairFibre → ℂ := K ∘ regularPairChart
  let u' : Space3 × RegularPairFibre → ℂ := u ∘ regularPairChart
  let f (P : Space3) := ∫ z, K' (P,z) * u' (P,z) ∂regularPairFibreMeasure
  have hK' := hK.comp_measurePreserving regularPairChart_preserving
  have hu' := hu.comp_measurePreserving regularPairChart_preserving
  have hI : Integrable (fun z => K' z * u' z) (volume.prod regularPairFibreMeasure) :=
    hK'.integrable_mul hu'
  have hf₂ := regularPairFibre_contract hK'.aestronglyMeasurable hu' hC hKrow
  have he : regularPairPosition K u = regularRemovedFourier f := by
    ext b
    let B (a : Modes 2) := cis (-⟪a.1 0 + a.1 1, b⟫_ℝ) * (K a * u a)
    change (∫ a, B a ∂dm 2) = _
    rw [← regularPairChart_preserving.integral_comp' B, regularRemovedFourier]
    have hφ : Measurable (fun P : Space3 => cis (-⟪P, b⟫_ℝ)) :=
      regularPairPhase_measurable (measurable_id.inner measurable_const).neg
    have hcomp : B ∘ regularPairChart =
        fun z => cis (-⟪z.1, b⟫_ℝ) * (K' z * u' z) := by
      funext z
      simp only [Function.comp_apply, B, regularPairChart_total, K', u']
    change (∫ z, (B ∘ regularPairChart) z ∂volume.prod regularPairFibreMeasure) = _
    rw [hcomp]
    have hph : Integrable (fun z : Space3 × RegularPairFibre =>
        cis (-⟪z.1, b⟫_ℝ) * (K' z * u' z)) (volume.prod regularPairFibreMeasure) := by
      refine hI.norm.mono' ((hφ.comp measurable_fst).aestronglyMeasurable.mul hI.1) ?_
      exact ae_of_all _ fun z => by
        rw [norm_mul, show ‖cis (-⟪z.1, b⟫_ℝ)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
    rw [integral_prod _ hph]
    simp only [f, integral_const_mul]
  rw [he, wickRemovedFourier_pair hI.integral_prod_left hg₁ hf₂.1 hg₂]
  have hW : Integrable (fun p : Space3 × RegularPairFibre =>
      ‖g p.1‖ * (‖K' p‖ * ‖u' p‖)) (volume.prod regularPairFibreMeasure) := by
    have hrow := regularPairFibre_contract
      (K := fun p : Space3 × RegularPairFibre => (‖K' p‖ : ℂ))
      (u := fun p : Space3 × RegularPairFibre => (‖u' p‖ : ℂ))
      (Complex.ofRealCLM.comp_memLp' hK'.norm).aestronglyMeasurable
      (Complex.ofRealCLM.comp_memLp' hu'.norm) hC
      (hKrow.mono fun p hp => ⟨Complex.ofRealCLM.comp_memLp' hp.1.norm, by
        simpa only [K', Function.comp_apply, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)] using hp.2⟩)
    have hrow' : MemLp (fun x : Space3 => ∫ y : RegularPairFibre,
        ‖K' (x,y)‖ * ‖u' (x,y)‖ ∂regularPairFibreMeasure) 2 volume := by
      refine hrow.1.norm.ae_eq (ae_of_all _ fun x => ?_)
      simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h := hg₂.norm.integrable_mul hrow'
    have hM : AEStronglyMeasurable (fun p : Space3 × RegularPairFibre =>
        ‖g p.1‖ * (‖K' p‖ * ‖u' p‖)) (volume.prod regularPairFibreMeasure) :=
      hg₂.norm.aestronglyMeasurable.comp_fst.mul
        (hK'.norm.aestronglyMeasurable.mul hu'.norm.aestronglyMeasurable)
    refine (integrable_prod_iff hM).mpr ⟨?_, ?_⟩
    · filter_upwards [(hK'.norm.integrable_mul hu'.norm).prod_right_ae] with p hp
      exact hp.const_mul _
    · refine h.congr (ae_of_all _ fun x => ?_)
      change ‖g x‖ * (∫ y : RegularPairFibre, ‖K' (x,y)‖ * ‖u' (x,y)‖
        ∂regularPairFibreMeasure) = ∫ y : RegularPairFibre,
          ‖‖g x‖ * (‖K' (x,y)‖ * ‖u' (x,y)‖)‖ ∂regularPairFibreMeasure
      simp only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
        (norm_nonneg _))), integral_const_mul]
  have hP : Integrable (fun p : Space3 × RegularPairFibre =>
      conj (K' p * u' p) * g p.1) (volume.prod regularPairFibreMeasure) := by
    refine hW.mono' (hI.aestronglyMeasurable.star.mul hg₂.aestronglyMeasurable.comp_fst) ?_
    exact ae_of_all _ fun p => by simp [mul_comm]
  change _ = ((2 * Real.pi)^3 : ℝ) * ∫ p : Space3 × RegularPairFibre,
    conj (K' p * u' p) * g p.1 ∂volume.prod regularPairFibreMeasure
  rw [integral_prod _ hP]
  congr 1
  apply integral_congr_ae
  filter_upwards [hI.prod_right_ae] with P hP'
  change conj (∫ z, K' (P,z) * u' (P,z) ∂regularPairFibreMeasure) * g P = _
  have hconj : (∫ y, conj (K' (P,y) * u' (P,y)) ∂regularPairFibreMeasure) =
      conj (∫ y, K' (P,y) * u' (P,y) ∂regularPairFibreMeasure) :=
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hP'
  rw [integral_mul_const, hconj]

end QG.Scalar.Fields
