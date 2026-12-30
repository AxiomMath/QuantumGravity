import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeLocalGradient
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgePullback
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterGradient

/-! The lower-edge localizer-adjoint gradient has the required Bochner integrability. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private intensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private localizeGradient from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient
open private continuous_varying_act from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterGradient
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192

/-- On a uniform strong chart ball the density gradient acted on by the
physical adjoint is measurable and its wave-intensity-weighted version
is Bochner integrable for every lower-edge pullback. -/
theorem newton_edge_adjoint_integrable (c : Constants) :
    ∃ r > (0 : ℝ),
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        ∀ (P : TrialEinsteinCenterPullback L) (N : ℕ) (β : ℝ) (x : ↥freeSpace),
          0 ≤ β → β ≤ r → ‖x‖ ≤ r →
          AEStronglyMeasurable (fun b =>
            P.localizeAdjoint b (trialEinsteinDensityGradient c N β (L.localize b x))) volume ∧
          Integrable (localizeGradient P c N β x) volume := by
  obtain ⟨K, hK, hBounds⟩ := newton_edge_pullback_bounds
  obtain ⟨s, C, hs, _, hDensity⟩ := trialEinsteinDensity_bounds c
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨s / K, div_pos hs hK₀, ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L P N β x hβ hβr hxr
  obtain ⟨_, hLoc, hAdjAll⟩ := hBounds c F j hj hq ℓ hℓ hℓ₁
  obtain ⟨hAdj, hAdjCont⟩ := hAdjAll P
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθR := edgeTaper_zero c F j hj hq
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  have hLocCont := trialEinsteinInstalledLocalizer_continuous L (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ x
  have hDensityCont : Continuous (trialEinsteinDensityGradient c N β) :=
    continuous_iff_continuousAt.mpr fun z =>
      (trialEinsteinDensityGradient_hasFDerivAt c N β z).continuousAt
  let : SecondCountableTopologyEither Space3 (↥freeSpace) :=
    secondCountableTopologyEither_of_left _ _
  have hCont : Continuous (fun b =>
      P.localizeAdjoint b (trialEinsteinDensityGradient c N β (L.localize b x))) :=
    continuous_varying_act P.localizeAdjoint _ hK hAdj hAdjCont (hDensityCont.comp hLocCont)
  refine ⟨hCont.aestronglyMeasurable, ?_⟩
  have hIntensity : Integrable (fun b => intensity (L.wave b) x) volume := by
    simpa only [intensity, pow_two] using
      (trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR x x).1
  have hWaveCont := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR x
  have hβs := hβr.trans (div_le_self hs.le hK)
  refine (hIntensity.const_mul (K * (C * s ^ 4))).mono'
    ((hWaveCont.norm.pow 2).smul hCont).aestronglyMeasurable (Eventually.of_forall fun b => ?_)
  have hxs : ‖L.localize b x‖ ≤ s := calc
    _ ≤ ‖L.localize b‖ * ‖x‖ := (L.localize b).le_opNorm x
    _ ≤ K * (s / K) := mul_le_mul (hLoc b) hxr (norm_nonneg _) hK₀.le
    _ = s := by rw [mul_comm, div_mul_cancel₀ _ hK₀.ne']
  have hB := (hDensity N s β (L.localize b x) hβ hβs hxs le_rfl).2.1
  change ‖intensity (L.wave b) x •
    P.localizeAdjoint b (trialEinsteinDensityGradient c N β (L.localize b x))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (((P.localizeAdjoint b).le_opNorm _).trans
    (mul_le_mul (hAdj b) hB (norm_nonneg _) hK₀.le)) (sq_nonneg _)

/-- The actual lower-edge localizer-adjoint limit holds for any installed
pullback along the moving inputs in the uniform small chart. -/
theorem newton_edge_local_gradient_installed (c : Constants) :
    ∃ r > (0 : ℝ), ∀ (F : Profiles) (a : ℝ) {q : ℝ} (hq : 1 ≤ q)
      (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (A : ℕ → ℝ) (hA : ∀ n, 1 ≤ A n),
      Tendsto j atTop atTop → Tendsto A atTop atTop →
      ∀ {u : ℕ → ↥freeSpace} {x : ↥freeSpace}, ‖x‖ < r → Tendsto u atTop (𝓝 x) →
      let L n := newtonEdgeOperators c F (j n) (hj n) hq (A n) (zero_lt_one.trans_le (hA n))
      ∀ (P : ∀ n, TrialEinsteinCenterPullback (L n)),
      let N n := j n ^ 4 - 2
      let β n := trialOrderedStageBeta a (j n)
      Tendsto (fun n => weakNorm ((∫ b, localizeGradient (P n) c (N n) (β n) (u n) b) -
        strongFree x • (trialEinsteinPhysicalRemainder c x • x +
          strongFree x • (trialEinsteinPhysicalGradient c).gradient x))) atTop (𝓝 0) := by
  obtain ⟨r, hr, hLimit⟩ := newton_edge_local_gradient c
  obtain ⟨s, hs, hIntegrable⟩ := newton_edge_adjoint_integrable c
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro F a q hq j hj A hA hjt hAt u x hx hu L P N β
  obtain ⟨_, hβ⟩ := edge_parameters a hjt
  have hEventually : ∀ᶠ n in atTop,
      AEStronglyMeasurable (fun b =>
        (P n).localizeAdjoint b (trialEinsteinDensityGradient c (N n) (β n) ((L n).localize b (u n))))
        volume ∧ Integrable (localizeGradient (P n) c (N n) (β n) (u n)) volume := by
    filter_upwards [hu.norm.eventually_lt_const (lt_min_iff.mp hx).2,
      hβ.eventually_lt_const hs] with n hn hb
    exact hIntegrable F (j n) (hj n) hq (A n) (zero_lt_one.trans_le (hA n)) (hA n)
      (P n) (N n) (β n) (u n) (by dsimp only [β, trialOrderedStageBeta]; positivity) hb.le hn.le
  exact hLimit F a hq j hj A hA hjt hAt (lt_min_iff.mp hx).1 hu P
    (hEventually.mono fun _ h => h.1) (hEventually.mono fun _ h => h.2)

end QG.Scalar.Laboratory
