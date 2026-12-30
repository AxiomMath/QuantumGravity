import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustmentRealization
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalGlobalWickCut
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalGroupUniqueness
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPhysicalLogProfile

/-! A common family of Wick spectra, Stone groups and finite cuts on the log chart. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Spectral

open private restTrialPoint from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private physicalRestCentre physicalRestCentre_massParameter
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private mixedAdjustmentProfile_bounded
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustmentRealization
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private measurable_physicalMixedDeflectionWeight norm_physicalMixedDeflectionWeight_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight

private abbrev logWickHilbert (c : Constants) (x : ℝ) :=
  fixedTotalOccupationSumHilbert (restTrialPoint c x) (restTrialPoint c x).property

private abbrev logWickCore (c : Constants) (x : ℝ) :=
  fixedTotalFiniteOccupations (restTrialPoint c x) (restTrialPoint c x).property

/-- One set of spectra, Stone groups and finite occupation cuts for all bounded
measurable profiles on the rest logarithmic mass chart. -/
structure MixedLogWickFamily (A : CollisionData) (c : Constants) where
  spectrum : (ℝ → ℝ) → ∀ x : ℝ, Spectrum (logWickHilbert c x)
  group : (ℝ → ℝ) → ∀ x : ℝ, BoundedInteraction.Group (logWickHilbert c x)
  cut : (ℝ → ℝ) → ∀ x : ℝ, ℕ → Op (logWickHilbert c x)
  entry : ∀ β : ℝ → ℝ, Measurable β → ∀ {B : ℝ}, (∀ t > 0, |β t| ≤ B) → ∀ x : ℝ,
    Stone (spectrum β x) (group β x).U ∧ IsGraphCore (spectrum β x).operator (logWickCore c x) ∧
    ∃ hD : logWickCore c x ≤ (spectrum β x).operator.domain,
      ∀ u v : logWickCore c x,
        ⟪v.val, (spectrum β x).operator ⟨u.val,hD u.property⟩⟫_ℂ =
          fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v
  pairing : ∀ β : ℝ → ℝ, Measurable β → ∀ {B : ℝ}, (∀ t > 0, |β t| ≤ B) → ∀ x : ℝ,
    ∀ (N : ℕ) (u v : (logWickHilbert c x).E),
      ⟪v, cut β x N u⟫_ℂ =
        fixedTotalLiftElement (trialPrescribedBlock A c β) (restTrialPoint c x) N
          (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)

set_option maxHeartbeats 1000000 in
/-- Select the groups and their exact finite compressions under one degree reserve. -/
theorem exists_mixedLogWickFamily (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ A : CollisionData, (∀ d, A.R d ≤ R d) → A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ c : Constants, Nonempty (MixedLogWickFamily A c) := by
  classical
  obtain ⟨R,hRA,hRp,hRc,hSpec⟩ := exists_trialPrescribed_fixedTotal_spectrum cap hcap
  refine ⟨R,hRA,hRp,hRc,?_⟩
  intro A hR hRatio hRs c
  let Valid (β : ℝ → ℝ) := Measurable β ∧ ∃ B : ℝ, ∀ t > 0, |β t| ≤ B
  let profile (β : ℝ → ℝ) : ℝ → ℝ := if Valid β then β else 0
  have hProfile (β : ℝ → ℝ) : Valid (profile β) := by
    have hZero : Valid 0 := ⟨measurable_const, 0, by simp⟩
    dsimp only [profile]
    split
    · assumption
    · exact hZero
  have hProfileEq (β : ℝ → ℝ) (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B) :
      profile β = β :=
    ite_eq_left (show Valid β from ⟨hβ,B,hB⟩)
  have hSpectrum (β : ℝ → ℝ) (x : ℝ) :
      ∃ (S : Spectrum (logWickHilbert c x)) (G : BoundedInteraction.Group (logWickHilbert c x)),
        Stone S G.U ∧ IsGraphCore S.operator (logWickCore c x) ∧
        ∃ hD : logWickCore c x ≤ S.operator.domain, ∀ u v : logWickCore c x,
          ⟪v.val, S.operator ⟨u.val,hD u.property⟩⟫_ℂ =
            fixedTotalOccupationCoreElement (trialPrescribedBlock A c (profile β)) u v := by
    obtain ⟨hm,B,hB⟩ := hProfile β
    exact hSpec A hR c (profile β) hm hB hRatio hRs (restTrialPoint c x).property
  choose S G hSG using hSpectrum
  have hCut (β : ℝ → ℝ) (x : ℝ) :=
    exists_fixedTotalWickCut_of_spectrum (trialPrescribedBlock A c (profile β)) (S β x)
      (hSG β x).2.2.choose (hSG β x).2.2.choose_spec
  choose U hU using hCut
  refine ⟨⟨S,G,U,?_,?_⟩⟩
  · intro β hβ B hB x
    simpa only [hProfileEq β hβ hB] using hSG β x
  · intro β hβ B hB x
    simpa only [hProfileEq β hβ hB] using hU β x

private theorem mixedLogWickGroup_ext {H : Hilbert} {F G : BoundedInteraction.Group H}
    (h : ∀ s u, F.U s u = G.U s u) : F = G := by
  have hU : F.U = G.U := funext fun s => LinearIsometryEquiv.ext (h s)
  cases F
  cases G
  cases hU
  rfl

set_option maxHeartbeats 1400000 in
/-- The angular dressing may use any continuous representative with the same
value at the evaluation mass. The middle group is the one of the actual trial. -/
theorem MixedLogWickFamily.crossing_eq {A : CollisionData} {c : Constants} {T : ℝ}
    (F : MixedLogWickFamily A c) (P : RealizedMixedPicard A c T) (hT : 0 < T)
    (r : MixedAdjustmentTrial T) (x : ℝ) (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
    (he : β (Real.exp x) = mixedAdjustmentProfile r (Real.exp x)) :
    fixedTotalPhysicalMixedDuhamel A c β hβ (restTrialPoint c x)
        (F.group (mixedAdjustmentProfile r) x)
        measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
        (ae_of_all _ norm_physicalMixedDeflectionWeight_le) =
      Real.exp x • mixedAdjustmentCorrection A c (fun q t => P.group q (physicalRestCentre c t))
        r ⟨Real.exp x,Real.exp_pos x⟩ := by
  let t : PositiveMassParameter := ⟨Real.exp x,Real.exp_pos x⟩
  let γ := mixedAdjustmentProfile r
  have hγ : ContinuousOn γ (Ioi 0) := continuousOn_mixedAdjustmentProfile r
  have hQ : physicalRestCentre c t = restTrialPoint c x :=
    physicalRestCentre_exp_eq_restTrialPoint c x
  have hP := P.entry r (physicalRestCentre c t)
  change _ = Real.exp x • fixedTotalMixedDeflectionCorrection A c γ hγ
    (physicalRestCentre c t) (P.group r (physicalRestCentre c t))
  rw [fixedTotalMixedDeflectionCorrection, physicalRestCentre_massParameter, smul_smul]
  change _ = (Real.exp x * (Real.exp x)⁻¹) • _
  rw [mul_inv_cancel₀ (Real.exp_pos x).ne', one_smul]
  rw [hQ] at hP ⊢
  obtain ⟨hPStone,hPCore,hPD,hPEntry⟩ := hP
  obtain ⟨hFStone,hFCore,hFD,hFEntry⟩ :=
    F.entry γ (measurable_mixedAdjustmentProfile r) (mixedAdjustmentProfile_bounded hT.le r) x
  have hGroup : F.group γ x = P.group r (restTrialPoint c x) :=
    mixedLogWickGroup_ext (fixedTotalWickGroups_apply_eq (trialPrescribedBlock A c γ)
      hFStone hPStone hFCore hPCore hFD hPD hFEntry hPEntry)
  have hAngular : trialMixedRestAngularKernel A c β (restTrialPoint c x) =
      trialMixedRestAngularKernel A c γ (restTrialPoint c x) := by
    rw [← hQ]
    funext v u i j
    change trialMixedRestAngularKernel A c β (fixedTotalMixedRestCentre c (Real.exp x) (Real.exp_pos x))
      v u i j = trialMixedRestAngularKernel A c γ
        (fixedTotalMixedRestCentre c (Real.exp x) (Real.exp_pos x)) v u i j
    rw [trialMixedRestAngularKernel_restCentre_apply, trialMixedRestAngularKernel_restCentre_apply, he]
  let K := trialMixedRestFibreKernel A c β hβ (restTrialPoint c x)
  let J := trialMixedRestFibreKernel A c γ hγ (restTrialPoint c x)
  have hColumn :
      K.columnOperator (H := (fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future).E)
        angularPhase = J.columnOperator angularPhase := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [K.columnOperator_ae_eq angularPhase f, J.columnOperator_ae_eq angularPhase f]
      with u hu hv
    rw [hu, hv]
    unfold BoundedFibreKernel.actColumn
    apply integral_congr_ae
    exact ae_of_all _ fun v => by
      change trialMixedRestAngularKernel A c β (restTrialPoint c x) v.1 u.1 v.2 u.2 • f v =
        trialMixedRestAngularKernel A c γ (restTrialPoint c x) v.1 u.1 v.2 u.2 • f v
      rw [hAngular]
  have hEndpoint (s : ℝ) :
      fixedTotalDressedPhysicalMixedColumn A c β hβ (restTrialPoint c x) s =
        fixedTotalDressedPhysicalMixedColumn A c γ hγ (restTrialPoint c x) s := by
    unfold fixedTotalDressedPhysicalMixedColumn
    rw [hColumn]
  change fixedTotalPhysicalMixedDuhamel A c β hβ (restTrialPoint c x) (F.group γ x) _ _ _ = _
  rw [hGroup]
  simp only [fixedTotalPhysicalMixedDuhamel, hEndpoint]

end QG.Scalar.Scattering
