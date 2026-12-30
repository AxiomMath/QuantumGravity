import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum

/-! The onto polar half-density map on the original Cartesian screen. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open private dialScreen_valid dialScreen_rep dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private polarPoint polarPoint_measurableEmbedding polarPoint_measurePreserving
  polar_weighted_measure radialDensity radialDensity_measurable
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private tip_polar_ac tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum

/-- The unweighted radial and solid-angle product carrier before screening. -/
abbrev AreaTipLp := Lp RealFrameFibre 2 radialAngularMeasure

/-- Product half-densities with the original angular screen almost everywhere. -/
def areaTipScreen : Submodule ℂ AreaTipLp where
  carrier := {u | ∀ᵐ q ∂radialAngularMeasure, Screen q.1.val (WithLp.ofLp (u q))}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero RealFrameFibre 2 radialAngularMeasure] with q hq
    rw [hq]
    exact screen_zero _
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu, hv, Lp.coeFn_add u v] with q hu hv hq
    rw [hq]
    exact screen_add hu hv
  smul_mem' := by
    intro z u hu
    filter_upwards [hu, Lp.coeFn_smul z u] with q hu hq
    rw [hq]
    exact screen_smul z hu

private def tipFactor (t : ℝ) (q : Angle × Ioi (0 : ℝ)) : ℂ :=
  (-Complex.I * (q.2.val : ℂ)) * Complex.exp (-Complex.I * (t * q.2.val : ℝ))

private theorem tipFactor_measurable (t : ℝ) : Measurable (tipFactor t) := by
  unfold tipFactor
  fun_prop

private theorem tipFactor_norm (t : ℝ) (q : Angle × Ioi (0 : ℝ)) :
    ‖tipFactor t q‖ = q.2.val := by
  simp [tipFactor, Complex.norm_exp, Complex.mul_re, Real.norm_of_nonneg q.2.property.le]

private theorem tipFactor_ne_zero (t : ℝ) (q : Angle × Ioi (0 : ℝ)) :
    tipFactor t q ≠ 0 :=
  norm_pos_iff.mp ((tipFactor_norm t q).symm ▸ q.2.property)

private theorem tipChart_factor (t : ℝ) (f : Amp) (q : Angle × Ioi (0 : ℝ)) :
    areaEnclosureTipChart t f q = tipFactor t q • packFrame f (polarPoint q) := by
  apply PiLp.ext
  intro i
  rw [areaEnclosureTipChart_apply, freeFlight]
  change _ = tipFactor t q * f (polarPoint q) i
  rw [tipFactor, ← show polarPoint q = q.2.val • q.1.val from rfl, tip_polar_radius]
  simp only [mul_assoc]

private theorem screen_polar_iff (q : Angle × Ioi (0 : ℝ)) (f : Fibre) :
    Screen (polarPoint q) f ↔ Screen q.1.val f := by
  have hn : (q.2.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt q.2.property)
  unfold Screen
  simp only [polarPoint, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
    ← Finset.mul_sum, mul_eq_zero, hn, false_or]

private theorem tip_pull_ae {P : Space3 → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ q ∂radialAngularMeasure, P (polarPoint q) :=
  tip_polar_ac.ae_le (polarPoint_measurePreserving.quasiMeasurePreserving.ae h)

private theorem tipChart_memLp (t : ℝ) (v : dialScreen) :
    MemLp (areaEnclosureTipChart t (frameRep (v : RealFrameAmbient))) 2 radialAngularMeasure :=
  (areaEnclosureTipChart_isometry t (dialScreen_valid v)).choose

private def tipScreenPoint (t : ℝ) (v : dialScreen) : areaTipScreen := by
  refine ⟨(tipChart_memLp t v).toLp _, ?_⟩
  filter_upwards [(tipChart_memLp t v).coeFn_toLp, tip_pull_ae (dialScreen_valid v).2] with q hq hS
  rw [hq, tipChart_factor]
  exact screen_smul _ ((screen_polar_iff q _).mp hS)

private theorem tipScreenPoint_ae (t : ℝ) (v : dialScreen) :
    ((tipScreenPoint t v : AreaTipLp) : Angle × Ioi (0 : ℝ) → RealFrameFibre) =ᵐ[radialAngularMeasure]
      areaEnclosureTipChart t (frameRep (v : RealFrameAmbient)) :=
  (tipChart_memLp t v).coeFn_toLp

private def tipScreenIsometry (t : ℝ) : dialScreen →ₗᵢ[ℂ] areaTipScreen where
  toFun := tipScreenPoint t
  map_add' u v := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [tipScreenPoint_ae t (u + v), tipScreenPoint_ae t u, tipScreenPoint_ae t v,
      Lp.coeFn_add (tipScreenPoint t u : AreaTipLp) (tipScreenPoint t v : AreaTipLp),
      tip_pull_ae (frameRep_add (u : RealFrameAmbient) (v : RealFrameAmbient))] with q hq hu hv hsum hf
    change _ = (((tipScreenPoint t u : AreaTipLp) + (tipScreenPoint t v : AreaTipLp)) q)
    rw [hq, hsum, Pi.add_apply, hu, hv]
    simp only [tipChart_factor]
    apply PiLp.ext
    intro i
    change tipFactor t q * frameRep ((u : RealFrameAmbient) + (v : RealFrameAmbient)) (polarPoint q) i =
      tipFactor t q * frameRep (u : RealFrameAmbient) (polarPoint q) i +
        tipFactor t q * frameRep (v : RealFrameAmbient) (polarPoint q) i
    rw [hf]
    exact mul_add _ _ _
  map_smul' z v := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [tipScreenPoint_ae t (z • v), tipScreenPoint_ae t v,
      Lp.coeFn_smul z (tipScreenPoint t v : AreaTipLp),
      tip_pull_ae (frameRep_smul z (v : RealFrameAmbient))] with q hq hv hsm hf
    change _ = ((z • (tipScreenPoint t v : AreaTipLp)) q)
    rw [hq, hsm, Pi.smul_apply, hv]
    simp only [tipChart_factor]
    apply PiLp.ext
    intro i
    change tipFactor t q * frameRep (z • (v : RealFrameAmbient)) (polarPoint q) i =
      z * (tipFactor t q * frameRep (v : RealFrameAmbient) (polarPoint q) i)
    rw [hf]
    exact mul_left_comm _ _ _
  norm_map' v := by
    change ‖(tipChart_memLp t v).toLp _‖ = ‖(v : RealFrameAmbient)‖
    rw [(areaEnclosureTipChart_isometry t (dialScreen_valid v)).choose_spec,
      ← ampLp_norm (dialScreen_valid v), dialScreen_rep v]

private def inverseTipProfile (t : ℝ) (u : AreaTipLp) :
    Space3 → RealFrameFibre :=
  Function.extend polarPoint (fun q => (tipFactor t q)⁻¹ • u q) 0

private theorem inverseTipProfile_pull (t : ℝ) (u : AreaTipLp) (q : Angle × Ioi (0 : ℝ)) :
    inverseTipProfile t u (polarPoint q) = (tipFactor t q)⁻¹ • u q :=
  polarPoint_measurableEmbedding.injective.extend_apply _ _ _

private theorem inverseTipProfile_memLp (t : ℝ) (u : AreaTipLp) :
    MemLp (inverseTipProfile t u) 2 volume := by
  rw [← polarPoint_measurePreserving.map_eq, polarPoint_measurableEmbedding.memLp_map_measure_iff,
    polar_weighted_measure]
  have hac : radialAngularMeasure.withDensity radialDensity ≪ radialAngularMeasure :=
    withDensity_absolutelyContinuous _ _
  have hm : AEStronglyMeasurable (inverseTipProfile t u ∘ polarPoint)
      (radialAngularMeasure.withDensity radialDensity) := by
    refine ((tipFactor_measurable t).inv.aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable u).mono_ac hac)).congr ?_
    exact Eventually.of_forall fun q => (inverseTipProfile_pull t u q).symm
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  rw [integrable_withDensity_iff_integrable_smul' radialDensity_measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((Lp.memLp u).norm.integrable_sq).congr (Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, inverseTipProfile_pull, radialDensity,
    ENNReal.toReal_ofReal (sq_nonneg _), norm_smul, norm_inv, tipFactor_norm, smul_eq_mul]
  field_simp [show q.2.val ≠ 0 from ne_of_gt q.2.property]

private theorem inverseTipProfile_valid (t : ℝ) (u : areaTipScreen) :
    Amplitude (fun k => WithLp.ofLp (inverseTipProfile t (u : AreaTipLp) k)) := by
  refine ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp'
    (inverseTipProfile_memLp t (u : AreaTipLp)), ?_⟩
  rw [← polarPoint_measurePreserving.map_eq, polarPoint_measurableEmbedding.ae_map_iff,
    polar_weighted_measure]
  apply (withDensity_absolutelyContinuous radialAngularMeasure radialDensity).ae_le
  filter_upwards [u.property] with q hq
  rw [inverseTipProfile_pull]
  exact screen_smul _ ((screen_polar_iff q _).mpr hq)

private theorem tipScreen_surjective (t : ℝ) : Function.Surjective (tipScreenIsometry t) := by
  intro u
  let f : Amp := fun k => WithLp.ofLp (inverseTipProfile t (u : AreaTipLp) k)
  let hf := inverseTipProfile_valid t u
  let v := dialScreenPoint f hf
  refine ⟨v, Subtype.ext (Lp.ext ?_)⟩
  have hv : frameRep (v : RealFrameAmbient) =ᵐ[volume] f := frameRep_ampLp hf
  filter_upwards [tipScreenPoint_ae t v, tip_pull_ae hv] with q hq hvq
  change (tipScreenPoint t v : AreaTipLp) q = (u : AreaTipLp) q
  rw [hq, tipChart_factor]
  have hp : packFrame (frameRep (v : RealFrameAmbient)) (polarPoint q) =
      inverseTipProfile t (u : AreaTipLp) (polarPoint q) := by
    exact congrArg (WithLp.toLp 2) hvq
  rw [hp, inverseTipProfile_pull, smul_smul, mul_inv_cancel₀ (tipFactor_ne_zero t q), one_smul]

/-- At every tip date the literal half-density chart is a complex unitary
onto the full screened product with measure `solid ⊗ dp`, for `p > 0`. -/
def areaEnclosureScreenPolar (t : ℝ) : dialScreen ≃ₗᵢ[ℂ] areaTipScreen :=
  LinearIsometryEquiv.ofSurjective (tipScreenIsometry t) (tipScreen_surjective t)

theorem areaEnclosureScreenPolar_ae (t : ℝ) (v : dialScreen) :
    ((areaEnclosureScreenPolar t v : AreaTipLp) : Angle × Ioi (0 : ℝ) → RealFrameFibre)
      =ᵐ[radialAngularMeasure] areaEnclosureTipChart t (frameRep (v : RealFrameAmbient)) :=
  tipScreenPoint_ae t v

/-- Every physical momentum mask is the radial indicator in the full
product screen. -/
theorem areaEnclosureScreenPolar_mask (t : ℝ) (v : dialScreen) (s : Set ℝ)
    (hs : MeasurableSet s) :
    ((areaEnclosureScreenPolar t (areaEnclosureScreenMomentum.P s v) : AreaTipLp) :
      Angle × Ioi (0 : ℝ) → RealFrameFibre) =ᵐ[radialAngularMeasure]
      ((fun q : Angle × Ioi (0 : ℝ) => q.2.val) ⁻¹' s).indicator
        ((areaEnclosureScreenPolar t v : AreaTipLp) : Angle × Ioi (0 : ℝ) → RealFrameFibre) := by
  have hm := areaEnclosureTipChart_momentum areaEnclosureScreenMomentum
    areaEnclosureScreenMomentum_mask t v s hs
  filter_upwards [areaEnclosureScreenPolar_ae t v,
    areaEnclosureScreenPolar_ae t (areaEnclosureScreenMomentum.P s v), hm] with q hq hcut hm
  rw [hcut, hm]
  by_cases hp : q.2.val ∈ s
  · simpa only [indicator_of_mem (show q ∈ (fun q : Angle × Ioi (0 : ℝ) => q.2.val) ⁻¹' s from hp)]
      using hq.symm
  · simp only [indicator_of_notMem (show q ∉ (fun q : Angle × Ioi (0 : ℝ) => q.2.val) ⁻¹' s from hp)]

end QG.Scalar.Laboratory
