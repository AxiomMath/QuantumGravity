import QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

/-! The downward momentum-conserving splitting block on the same spectator fibres. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private SplitPlane splitMeasure incidentMeasure splitCoordinates splitCoordinates_preserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private integral_mul_le_sqrt from QG.Boson.TripleBound

section

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]

private def splitEquiv : (SplitPlane × Y) ≃ᵐ (Space3 × (Space3 × Y)) where
  toFun := splitCoordinates
  invFun q := ((q.1, q.2.1 - q.1), q.2.2)
  left_inv := by rintro ⟨⟨k, p⟩, s⟩; simp [splitCoordinates, add_comm k p]
  right_inv := by rintro ⟨k, q, s⟩; simp [splitCoordinates, add_comm k]
  measurable_toFun := (splitCoordinates_preserving ν).measurable
  measurable_invFun := (measurable_fst.prodMk (measurable_snd.fst.sub measurable_fst)).prodMk
    measurable_snd.snd

private abbrev fibreMeasure := (incidentMeasure ν).prod (volume : Measure Space3)

private def fibreCoordinates (p : (Space3 × Y) × Space3) : SplitPlane × Y :=
  ((p.2, p.1.1 - p.2), p.1.2)

private theorem fibreCoordinates_preserving :
    MeasurePreserving (fibreCoordinates (Y := Y)) (fibreMeasure ν) (splitMeasure ν) := by
  change MeasurePreserving ((splitEquiv ν).symm ∘ Prod.swap) _ _
  exact ((splitCoordinates_preserving ν).symm (splitEquiv ν)).comp Measure.measurePreserving_swap

private def adjointIntegrand (K : SplitPlane × Y → ℂ) (g : SplitPlane × Y → ℂ)
    (p : (Space3 × Y) × Space3) : ℂ :=
  conj (K (fibreCoordinates p)) * g (fibreCoordinates p)

private def adjointRow (K : SplitPlane × Y → ℂ) (g : SplitPlane × Y → ℂ)
    (x : Space3 × Y) : ℂ := ∫ k : Space3, adjointIntegrand K g (x,k)

variable {K : SplitPlane × Y → ℂ} (hK : Measurable K) {M : Space3 → ℝ}
  (hM : MemLp M 2 volume) (hbound : ∀ z, ‖K z‖ ≤ ‖M z.1.1‖)

include hK hM hbound

private theorem adjointRow_memLp {g : SplitPlane × Y → ℂ} (hg : MemLp g 2 (splitMeasure ν)) :
    MemLp (adjointRow K g) 2 (incidentMeasure ν) := by
  let u := g ∘ fibreCoordinates (Y := Y)
  have hu : MemLp u 2 (fibreMeasure ν) := hg.comp_measurePreserving (fibreCoordinates_preserving ν)
  let m (x : Space3 × Y) := Real.sqrt (∫ k : Space3, ‖u (x,k)‖ ^ 2)
  have hi := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hm : MemLp m 2 (incidentMeasure ν) := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hi.integral_prod_left.aestronglyMeasurable)).mpr
    simpa only [m, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using hi.integral_prod_left
  have hrows : ∀ᵐ x ∂incidentMeasure ν, MemLp (fun k : Space3 => u (x,k)) 2 volume := by
    filter_upwards [hu.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with x hmeas hint
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
  have hJ : AEStronglyMeasurable (adjointIntegrand K g) (fibreMeasure ν) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      ((hK.comp (fibreCoordinates_preserving ν).measurable).aestronglyMeasurable)).mul
      hu.aestronglyMeasurable
  refine (hm.const_mul (Real.sqrt (∫ k, ‖M k‖ ^ 2))).mono' hJ.integral_prod_right' ?_
  filter_upwards [hrows, hJ.prodMk_left] with x hx hmeas
  let A (k : Space3) := ‖M k‖ * ‖u (x,k)‖
  have hA : Integrable A volume := hM.norm.integrable_mul hx.norm
  have hpoint (k : Space3) : ‖adjointIntegrand K g (x,k)‖ ≤ A k := by
    rw [adjointIntegrand, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hbound (fibreCoordinates (x,k))) (norm_nonneg _)
  have hInt := hA.mono' hmeas (ae_of_all _ hpoint)
  have hholder := integral_mul_le_sqrt hM.norm hx.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hInt.norm hA hpoint).trans hholder)

/-- The Hilbert adjoint integrates the outgoing pair against the conjugate
coefficient at fixed total momentum and unchanged spectator coordinates. -/
theorem rareReturn_splitBlock_adjoint_ae (g : Lp ℂ 2 (splitMeasure ν)) :
    (rareReturn_splitBlock ν hK hM hbound).adjoint g =ᵐ[incidentMeasure ν] fun x =>
      ∫ k : Space3, conj (K ((k, x.1-k), x.2)) * g ((k, x.1-k), x.2) := by
  let B := rareReturn_splitBlock ν hK hM hbound
  have hg := adjointRow_memLp ν hK hM hbound (Lp.memLp g)
  let G := hg.toLp (adjointRow K g)
  have hEq : B.adjoint g = G := by
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
    let P (z : SplitPlane × Y) := ⟪B f z, g z⟫_ℂ
    let Q (x : (Space3 × Y) × Space3) := P (fibreCoordinates x)
    have hP : Integrable P (splitMeasure ν) := L2.integrable_inner (B f) g
    have hQ : Integrable Q (fibreMeasure ν) :=
      (fibreCoordinates_preserving ν).integrable_comp_of_integrable hP
    have hmap := integral_map (fibreCoordinates_preserving ν).measurable.aemeasurable
      ((fibreCoordinates_preserving ν).map_eq.symm ▸ hP.aestronglyMeasurable)
    rw [(fibreCoordinates_preserving ν).map_eq] at hmap
    calc
      _ = ∫ x, Q x ∂fibreMeasure ν := hmap
      _ = ∫ x : Space3 × Y, (∫ k : Space3, Q (x,k)) ∂incidentMeasure ν := integral_prod _ hQ
      _ = _ := by
        have hq : ∀ᵐ p ∂fibreMeasure ν, Q p = conj (f p.1) * adjointIntegrand K g p := by
          filter_upwards [(fibreCoordinates_preserving ν).quasiMeasurePreserving.ae
            (rareReturn_splitBlock_ae ν hK hM hbound f)] with p hp
          change B f (fibreCoordinates p) = K (fibreCoordinates p) * f (splitCoordinates (fibreCoordinates p)).2 at hp
          have hback : (splitCoordinates (fibreCoordinates p)).2 = p.1 := by
            rcases p with ⟨⟨q,s⟩,k⟩
            simp [splitCoordinates, fibreCoordinates]
          simp only [Q, P, RCLike.inner_apply', adjointIntegrand]
          rw [hp, hback, map_mul]
          ring
        apply integral_congr_ae
        filter_upwards [Measure.ae_ae_of_ae_prod hq, hg.coeFn_toLp] with x hx hG
        have he := integral_congr_ae hx
        rw [RCLike.inner_apply']
        change (∫ k : Space3, Q (x,k)) = conj (f x) * G x
        rw [he, integral_const_mul, show G x = adjointRow K g x from hG]
        rfl
  exact hEq.symm ▸ hg.coeFn_toLp

end

end QG.Scalar.Fields
