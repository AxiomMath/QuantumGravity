import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
import QG.Scalar.Geometry.Dirichlet.TranslationLaw
import QG.Scalar.Geometry.Dirichlet.PositionOrbit
import QG.Scalar.Scattering.Delay.DelayPairPosition

/-! Spatial translation on the selected strong cubic contraction. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private amplitude_translate realMate_translate from QG.Scalar.Geometry.Dirichlet.PositionOrbit
open private pair_translate translate_cancel from QG.Scalar.Geometry.Dirichlet.TranslationLaw
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private trialEinsteinStrongSymbol from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

private def frameTranslate (x : Space3) (u : realFrameSpace) : realFrameSpace :=
  realFrameOfAmp _ ⟨amplitude_translate (frameRep_real u).1 x, by
    rw [realMate_translate]
    filter_upwards [(frameRep_real u).2] with k hk
    simp only [DS.translate, hk]⟩

private theorem frameTranslate_rep (x : Space3) (u : realFrameSpace) :
    frameRep (frameTranslate x u) =ᵐ[volume] DS.translate x (frameRep u) :=
  realFrameOfAmp_rep _ _

private theorem configurationTranslate (x : Space3) (u : realFrameSpace) :
    configuration (frameTranslate x u) =ᵐ[volume] DS.translate x (configuration u) := by
  refine (undo_congr (frameTranslate_rep x u)).trans (Eventually.of_forall fun k => ?_)
  exact congrFun (undo_smul (cis (-⟪k, x⟫_ℝ)) (frameRep u)) k

private theorem frameTranslate_cancel (x : Space3) (u : realFrameSpace) :
    frameTranslate (-x) (frameTranslate x u) = u := by
  apply Subtype.ext
  apply frameRep_ext
  refine (frameTranslate_rep (-x) (frameTranslate x u)).trans ?_
  filter_upwards [frameTranslate_rep x u] with k hk
  calc
    DS.translate (-x) (frameRep (frameTranslate x u)) k =
        DS.translate (-x) (DS.translate x (frameRep u)) k :=
      congrArg (fun v : Component → ℂ => cis (-⟪k, -x⟫_ℝ) • v) hk
    _ = frameRep u k := congrFun (translate_cancel x _) k

private theorem frameTranslate_inner (x : Space3) (u v : realFrameSpace) :
    ⟪frameTranslate x u, frameTranslate x v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [realFrame_inner_rep, realFrame_inner_rep,
    realFrame_pair_congr (frameTranslate_rep x u) (frameTranslate_rep x v), pair_translate]

private theorem shiftTranslate (x : Space3) {y : Amp} (hy : Amplitude y) :
    shift (DS.translate x y) = frameTranslate x (shift y) := by
  apply ext_inner_left ℝ
  intro u
  have h := frameTranslate_cancel (-x) u
  rw [neg_neg] at h
  rw [← h, shift_inner _ (amplitude_translate hy x), frameTranslate_inner, shift_inner _ hy,
    realFrame_pair_congr (configurationTranslate x _) EventuallyEq.rfl, pair_translate]

private theorem spinTripleTranslate (x : Space3) (a b d : Component)
    (K : Shell 3 → ℂ) (u v w : Amp) (p : Space3 × Space3) :
    spinTriple a b d K (DS.translate x u) (DS.translate x v) (DS.translate x w) p =
      spinTriple a b d K u v w p := by
  have hPhase :
      cis (-⟪p.1, x⟫_ℝ) * cis (-⟪p.2, x⟫_ℝ) * cis (-⟪-p.1-p.2, x⟫_ℝ) = 1 := by
    rw [← cis_add_delay, ← cis_add_delay]
    have h : -⟪p.1, x⟫_ℝ + -⟪p.2, x⟫_ℝ + -⟪-p.1-p.2, x⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_neg_left]
      ring
    rw [h]
    simp [cis]
  simp only [spinTriple, DS.translate, Pi.smul_apply, smul_eq_mul]
  linear_combination K (planeTriple p) * u p.1 a * v p.2 b * w (-p.1-p.2) d * hPhase

private theorem strongRieszTranslate (c : Constants) (x : Space3) (u v : realFrameSpace) :
    trialEinsteinStrongRiesz c (frameTranslate x u) (frameTranslate x v) =
      frameTranslate x (trialEinsteinStrongRiesz c u v) := by
  apply ext_inner_right ℝ
  intro w
  have hw := frameTranslate_cancel (-x) w
  rw [neg_neg] at hw
  let w' := frameTranslate (-x) w
  change frameTranslate x w' = w at hw
  rw [← hw, frameTranslate_inner, trialEinsteinStrongRiesz_inner, trialEinsteinStrongRiesz_inner]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  refine (integral_congr_ae (spinTriple_congr _ _ _ _
    ((frameTranslate_rep x u).mono (fun k h => congrFun h (a 0)))
    ((frameTranslate_rep x v).mono (fun k h => congrFun h (a 1)))
    ((frameTranslate_rep x w').mono (fun k h => congrFun h (a 2))))).trans ?_
  exact integral_congr_ae (Eventually.of_forall (spinTripleTranslate x _ _ _ _ _ _ _))

private theorem translate_weight (x : Space3) (w : Space3 → ℝ) (y : Amp) :
    weightedAmp (DS.translate x y) w = DS.translate x (weightedAmp y w) := by
  funext k a
  simp only [weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- The actual uncut inverse shear commutes with physical spatial translations
on the order-two energy space. All representative equalities use Lebesgue measure. -/
theorem trialEinsteinInverse_translate (c : Constants) (x : Space3) {y : Amp} (hy : X 2 y) :
    trialEinsteinInverse c (DS.translate x y) =ᵐ[volume] DS.translate x (trialEinsteinInverse c y) := by
  rw [trialEinsteinInverse, trialEinsteinInverse, trialStrongWhiteInput_coordinates hy,
    trialStrongWhiteInput_coordinates (X_translate hy x),
    show xWeight 2 (DS.translate x y) = DS.translate x (xWeight 2 y) from translate_weight x _ y,
    shiftTranslate x hy, strongRieszTranslate]
  let w := trialEinsteinStrongRiesz c (shift (xWeight 2 y)) (shift (xWeight 2 y))
  filter_upwards [configurationTranslate x w] with k hk
  funext a
  simp only [trialEnergyConfiguration]
  simp only [weightedAmp, DS.translate, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul]
  rw [congrFun hk a]
  simp only [DS.translate, Pi.smul_apply, smul_eq_mul]
  ring

end QG.Scalar.Scattering
