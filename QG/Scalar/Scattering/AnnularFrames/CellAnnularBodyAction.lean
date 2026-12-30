import QG.Scalar.Scattering.AnnularFrames.CellAnnularWindowIntertwiner
import QG.Scalar.Scattering.Reserves.FourReserveHilbertColumns

/-! The rotation representation and physical antiunitary on each full body cut. -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

open private halfTurn_sq spinScreened_conj_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpinChart
open private rotateScreenedTripleWave ae_tripleSpinRotateClass from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenLp
open private measurable_sectionLp from QG.Scalar.Scattering.Reserves.FourReserveHilbertColumns

set_option maxHeartbeats 1000000

private abbrev BodyPoint (b : Bool) := VacancySO3 × sortedTriplePieceLengths b

private instance (b : Bool) : IsFiniteMeasure (sortedTriplePieceLengthMeasure b) :=
  ⟨(sortedTriplePieceLengthMeasure_univ b).trans_lt (measure_lt_top _ _)⟩

private instance (b : Bool) : IsFiniteMeasure (tripleCoefficientMeasure b) := by
  unfold tripleCoefficientMeasure
  infer_instance

private def bodyShift (b : Bool) {T : VacancySO3 → VacancySO3}
    (hT : MeasurePreserving T vacancySO3Haar vacancySO3Haar) :
    TripleBodyScreenLp b →ₗᵢ[ℂ] TripleBodyScreenLp b := by
  let h := hT.prod (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  let L := Lp.compMeasurePreservingₗᵢ ℂ _ h (E := FixedTotalSpin 1) (p := 2)
  let hs (f : TripleBodyScreenLp b) : L f.val ∈ TripleBodyScreenLp b := by
    have hf : ∀ᵐ z ∂tripleCoefficientMeasure b,
      SpinScreened (tripleBodyMomentum b z.2) (f.val z).ofLp := f.property
    filter_upwards [h.quasiMeasurePreserving.ae hf, Lp.coeFn_compMeasurePreserving f.val h]
      with z hz hL
    change SpinScreened (tripleBodyMomentum b z.2) ((L f.val) z).ofLp
    rwa [show (L f.val) z = f.val (T z.1, z.2) from hL]
  exact
    { toFun := fun f => ⟨L f.val, hs f⟩
      map_add' := fun f g => Subtype.ext (L.map_add f.val g.val)
      map_smul' := fun c f => Subtype.ext (L.map_smul c f.val)
      norm_map' := fun f => L.norm_map f.val }

private theorem ae_bodyShift (b : Bool) {T : VacancySO3 → VacancySO3}
    (hT : MeasurePreserving T vacancySO3Haar vacancySO3Haar) (f : TripleBodyScreenLp b) :
    ⇑(bodyShift b hT f).val =ᵐ[tripleCoefficientMeasure b] fun z => f.val (T z.1, z.2) :=
  Lp.coeFn_compMeasurePreserving f.val (hT.prod (MeasurePreserving.id (sortedTriplePieceLengthMeasure b)))

private abbrev bodyLeft (b : Bool) (h : VacancySO3) :=
  bodyShift b (measurePreserving_mul_left vacancySO3Haar h⁻¹)

private theorem bodyLeft_mul (b : Bool) (h k : VacancySO3) (f : TripleBodyScreenLp b) :
    bodyLeft b (h * k) f = bodyLeft b h (bodyLeft b k f) := by
  apply Subtype.ext
  apply Lp.ext
  let hP := (measurePreserving_mul_left vacancySO3Haar h⁻¹).prod
    (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  filter_upwards [ae_bodyShift b (measurePreserving_mul_left vacancySO3Haar (h * k)⁻¹) f,
    ae_bodyShift b (measurePreserving_mul_left vacancySO3Haar h⁻¹) (bodyLeft b k f),
    hP.quasiMeasurePreserving.ae (ae_bodyShift b (measurePreserving_mul_left vacancySO3Haar k⁻¹) f)]
    with z h₁ h₂ h₃
  rw [h₁, h₂, show (bodyLeft b k f).val (h⁻¹ * z.1, z.2) = _ from h₃, mul_inv_rev, mul_assoc]
  rfl

private theorem bodyLeft_one (b : Bool) (f : TripleBodyScreenLp b) : bodyLeft b 1 f = f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_bodyShift b (measurePreserving_mul_left vacancySO3Haar (1 : VacancySO3)⁻¹) f]
    with z hz
  change (bodyLeft b 1 f).val z = f.val ((1 : VacancySO3)⁻¹ * z.1, z.2) at hz
  rwa [inv_one, one_mul, Prod.mk.eta] at hz

/-- Proper rotations pull back the orientation variable and leave the body screen unchanged. -/
def tripleBodyRotation (b : Bool) (h : VacancySO3) : TripleBodyScreenLp b ≃ₗᵢ[ℂ] TripleBodyScreenLp b :=
  LinearIsometryEquiv.ofSurjective (bodyLeft b h) fun f =>
    ⟨bodyLeft b h⁻¹ f, by rw [← bodyLeft_mul, mul_inv_cancel, bodyLeft_one]⟩

theorem ae_tripleBodyRotation (b : Bool) (h : VacancySO3) (f : TripleBodyScreenLp b) :
    ⇑(tripleBodyRotation b h f).val =ᵐ[tripleCoefficientMeasure b] fun z => f.val (h⁻¹ * z.1, z.2) :=
  ae_bodyShift b (measurePreserving_mul_left vacancySO3Haar h⁻¹) f

theorem tripleBodyRotation_mul (b : Bool) (h k : VacancySO3) (f : TripleBodyScreenLp b) :
    tripleBodyRotation b (h*k) f = tripleBodyRotation b h (tripleBodyRotation b k f) :=
  bodyLeft_mul b h k f

instance tripleBodyScreenMeasurable (b : Bool) : MeasurableSpace (TripleBodyScreenLp b) := borel _

instance tripleBodyScreenBorel (b : Bool) : BorelSpace (TripleBodyScreenLp b) := ⟨rfl⟩

instance tripleBodyScreenSecondCountable (b : Bool) : SecondCountableTopology (TripleBodyScreenLp b) := by
  let : IsSeparable (tripleCoefficientMeasure b) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let : SecondCountableTopology (Lp (FixedTotalSpin 1) 2 (tripleCoefficientMeasure b)) :=
    Lp.SecondCountableTopology
  unfold TripleBodyScreenLp
  infer_instance

/-- Every inverse-rotation orbit is Borel in the Hilbert topology. -/
theorem measurable_tripleBodyRotation (b : Bool) (f : TripleBodyScreenLp b) :
    Measurable (fun h : VacancySO3 => tripleBodyRotation b h f) := by
  classical
  let μ := tripleCoefficientMeasure b
  let : MeasurableSpace (Lp (FixedTotalSpin 1) 2 μ) := borel _
  let : BorelSpace (Lp (FixedTotalSpin 1) 2 μ) := ⟨rfl⟩
  let F (z : VacancySO3 × BodyPoint b) := f.val (z.1⁻¹ * z.2.1, z.2.2)
  have hF : Measurable F := (Lp.stronglyMeasurable f.val).measurable.comp <|
    (measurable_fst.inv.mul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hclosed : IsClosed (TripleBodyScreenLp b : Set (Lp (FixedTotalSpin 1) 2 μ)) :=
    isClosed_screenedTripleWave _ _
  have he : Topology.IsClosedEmbedding (Subtype.val : TripleBodyScreenLp b → Lp (FixedTotalSpin 1) 2 μ) :=
    Topology.IsClosedEmbedding.subtypeVal hclosed
  apply he.measurableEmbedding.measurable_comp_iff.mp
  change Measurable (fun h : VacancySO3 => (tripleBodyRotation b h f).val)
  convert measurable_sectionLp (ν := μ) hF using 1
  funext h
  symm
  change (if hm : MemLp (fun z => F (h, z)) 2 μ then hm.toLp _ else 0) = _
  have hae : ⇑(tripleBodyRotation b h f).val =ᵐ[μ] fun z => F (h, z) :=
    ae_tripleBodyRotation b h f
  have hmem : MemLp (fun z => F (h, z)) 2 μ := (Lp.memLp _).ae_eq hae
  rw [dite_eq_left hmem]
  exact Lp.ext (hmem.coeFn_toLp.trans hae.symm)

private def spinConjReal : FixedTotalSpin 1 ≃ₗᵢ[ℝ] FixedTotalSpin 1 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => Complex.conjLIE)

private def spinConj : FixedTotalSpin 1 ≃ₗᵢ⋆[ℂ] FixedTotalSpin 1 where
  toEquiv := spinConjReal.toEquiv
  map_add' := spinConjReal.map_add
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    funext i
    exact map_mul conj c (x.ofLp i)
  norm_map' := spinConjReal.norm_map

private theorem spinConj_apply (x : FixedTotalSpin 1) :
    spinConj x = WithLp.toLp 2 (fun i => conj (x.ofLp i)) := rfl

private def conjugateScreened (b : Bool) :
    TripleBodyScreenLp b →ₛₗᵢ[starRingEnd ℂ] screenedTripleWave (tripleCoefficientMeasure b)
      (fun z => -tripleBodyMomentum b z.2) := by
  let L := spinConj.toContinuousLinearEquiv.toContinuousLinearMap
  let hs (f : TripleBodyScreenLp b) : L.compLp f.val ∈ screenedTripleWave (tripleCoefficientMeasure b)
      (fun z => -tripleBodyMomentum b z.2) := by
    have hf : ∀ᵐ z ∂tripleCoefficientMeasure b,
      SpinScreened (tripleBodyMomentum b z.2) (f.val z).ofLp := f.property
    filter_upwards [hf, L.coeFn_compLp' f.val] with z h₁ h₂
    change SpinScreened (-tripleBodyMomentum b z.2) ((L.compLp f.val) z).ofLp
    rw [h₂, show L (f.val z) = spinConj (f.val z) from rfl, spinConj_apply]
    exact spinScreened_conj_neg h₁
  refine
    { toFun := fun f => ⟨L.compLp f.val, hs f⟩
      map_add' := fun f g => Subtype.ext ((L.compLpₗ 2 (tripleCoefficientMeasure b)).map_add f.val g.val)
      map_smul' := fun c f => Subtype.ext ((L.compLpₗ 2 (tripleCoefficientMeasure b)).map_smulₛₗ c f.val)
      norm_map' := fun f => ?_ }
  change ‖L.compLp f.val‖ = ‖f.val‖
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
  exact (L.coeFn_compLp' f.val).mono fun z hz => (congrArg norm hz).trans (spinConj.norm_map _)

private theorem halfTurn_neg_body (b : Bool) (d : sortedTriplePieceLengths b) :
    (tripleMatrixRotation vacancyFrameHalfTurn).val ∘ (-tripleBodyMomentum b d) = tripleBodyMomentum b d := by
  have h : (tripleMatrixRotation vacancyFrameHalfTurn).val ∘ tripleBodyMomentum b d =
      -tripleBodyMomentum b d := by
    rw [← tripleChartMomentum_body]
    simpa only [tripleChartMomentum, tripleBodyMomentum, one_mul] using
      sortedTriplePieceChart_symm_reverse b (1, d)
  funext i
  have hi := congrFun h i
  change (tripleMatrixRotation vacancyFrameHalfTurn).val (-(tripleBodyMomentum b d i)) = _
  rw [map_neg, show (tripleMatrixRotation vacancyFrameHalfTurn).val (tripleBodyMomentum b d i) =
    -tripleBodyMomentum b d i from hi, neg_neg]

private abbrev bodyRight (b : Bool) := bodyShift b (regularHaar_right vacancyFrameHalfTurn)

private abbrev halfTurnSpin (b : Bool) :=
  rotateScreenedTripleWave (μ := tripleCoefficientMeasure b) (p := fun z => -tripleBodyMomentum b z.2)
    (q := tripleBodyMomentum b ∘ Prod.snd) (fun _ => vacancyFrameHalfTurn) measurable_const
    (ae_of_all _ fun z i => neg_ne_zero.mpr (tripleBodyMomentum_nonzero b z.2 i))
    (ae_of_all _ fun z => halfTurn_neg_body b z.2)

private def bodyMate (b : Bool) :
    TripleBodyScreenLp b →ₛₗᵢ[starRingEnd ℂ] TripleBodyScreenLp b :=
  (halfTurnSpin b).comp ((conjugateScreened b).comp (bodyRight b))

private theorem ae_bodyMate (b : Bool) (f : TripleBodyScreenLp b) :
    ⇑(bodyMate b f).val =ᵐ[tripleCoefficientMeasure b] fun z => tripleSpinRotate vacancyFrameHalfTurn
      (WithLp.toLp 2 (fun i => conj ((f.val (z.1 * vacancyFrameHalfTurn, z.2)).ofLp i))) := by
  let L := spinConj.toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [ae_tripleSpinRotateClass (μ := tripleCoefficientMeasure b)
      (p := fun z => -tripleBodyMomentum b z.2) (q := tripleBodyMomentum b ∘ Prod.snd)
      (fun _ => vacancyFrameHalfTurn) measurable_const
      (ae_of_all _ fun z i => neg_ne_zero.mpr (tripleBodyMomentum_nonzero b z.2 i))
      (ae_of_all _ fun z => halfTurn_neg_body b z.2) (conjugateScreened b (bodyRight b f)),
    L.coeFn_compLp' (bodyRight b f).val, ae_bodyShift b (regularHaar_right vacancyFrameHalfTurn) f]
    with z h₁ h₂ h₃
  rw [show (bodyMate b f).val z = _ from h₁]
  change tripleSpinRotate vacancyFrameHalfTurn ((L.compLp (bodyRight b f).val) z) = _
  rw [h₂, h₃]
  rfl

private theorem bodyMate_involutive (b : Bool) : Involutive (bodyMate b) := by
  intro f
  apply Subtype.ext
  apply Lp.ext
  let hP := (regularHaar_right vacancyFrameHalfTurn).prod (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  have hs : ∀ᵐ z ∂tripleCoefficientMeasure b,
      SpinScreened (tripleBodyMomentum b z.2) (f.val z).ofLp := f.property
  filter_upwards [ae_bodyMate b (bodyMate b f), hP.quasiMeasurePreserving.ae (ae_bodyMate b f),
    hs] with z h₁ h₂ hs
  change (bodyMate b f).val (z.1 * vacancyFrameHalfTurn, z.2) = tripleSpinRotate vacancyFrameHalfTurn
    (WithLp.toLp 2 (fun i => conj ((f.val ((z.1 * vacancyFrameHalfTurn) * vacancyFrameHalfTurn, z.2)).ofLp i)))
    at h₂
  rw [h₁, h₂, mul_assoc, halfTurn_sq, mul_one]
  have hc : (WithLp.toLp 2 (fun i => conj
      ((tripleSpinRotate vacancyFrameHalfTurn (spinConj (f.val z))).ofLp i)) : FixedTotalSpin 1) =
      tripleSpinRotate vacancyFrameHalfTurn (f.val z) := by
    apply WithLp.ofLp_injective 2
    funext i
    rw [WithLp.ofLp_toLp, tripleSpinRotate_conj]
    have hconj : (WithLp.toLp 2 (fun j => conj ((spinConj (f.val z)).ofLp j)) : FixedTotalSpin 1) =
        f.val z := by
      apply WithLp.ofLp_injective 2
      funext j
      simp only [WithLp.ofLp_toLp, spinConj_apply, starRingEnd_self_apply]
    rw [hconj]
  change tripleSpinRotate vacancyFrameHalfTurn (WithLp.toLp 2 (fun i => conj
      ((tripleSpinRotate vacancyFrameHalfTurn (spinConj (f.val z))).ofLp i))) = f.val z
  rw [hc, tripleSpinRotate_halfTurn_involutive b z.2 hs]

/-- Physical reversal is the right half-turn in orientation, conjugation, and the
matching half-turn on the body spin indices. -/
def tripleBodyMate (b : Bool) :
    TripleBodyScreenLp b ≃ₗᵢ⋆[ℂ] TripleBodyScreenLp b :=
  LinearIsometryEquiv.ofSurjective (bodyMate b) (bodyMate_involutive b).surjective

theorem ae_tripleBodyMate (b : Bool) (f : TripleBodyScreenLp b) :
    ⇑(tripleBodyMate b f).val =ᵐ[tripleCoefficientMeasure b] fun z => tripleSpinRotate vacancyFrameHalfTurn
      (WithLp.toLp 2 (fun i => conj ((f.val (z.1 * vacancyFrameHalfTurn, z.2)).ofLp i))) :=
  ae_bodyMate b f

theorem tripleBodyMate_involutive (b : Bool) : Involutive (tripleBodyMate b) := bodyMate_involutive b

theorem tripleBodyMate_commutes (b : Bool) (h : VacancySO3) :
    Function.Commute (tripleBodyMate b) (tripleBodyRotation b h) := by
  intro f
  apply Subtype.ext
  apply Lp.ext
  let hL := (measurePreserving_mul_left vacancySO3Haar h⁻¹).prod
    (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  let hR := (regularHaar_right vacancyFrameHalfTurn).prod (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))
  filter_upwards [ae_tripleBodyMate b (tripleBodyRotation b h f),
    ae_tripleBodyRotation b h (tripleBodyMate b f),
    hL.quasiMeasurePreserving.ae (ae_tripleBodyMate b f),
    hR.quasiMeasurePreserving.ae (ae_tripleBodyRotation b h f)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, show (tripleBodyMate b f).val (h⁻¹ * z.1, z.2) = _ from h₃,
    show (tripleBodyRotation b h f).val (z.1 * vacancyFrameHalfTurn, z.2) = _ from h₄]
  simp only [Prod.map_fst, Prod.map_snd, id_eq, mul_assoc]

end QG.Scalar.Scattering.AnnularFrame
