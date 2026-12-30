import QG.Scalar.Fields.Newton.Cubic.NewtonKickDyads
import QG.Scalar.Fields.Newton.Cubic.NewtonKickTrial
import QG.Scalar.Fields.Newton.Cubic.NewtonShearedWick
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Laboratory.Newton.Flow.NewtonEinsteinCompression
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! A neighbourhood of the original sheared centre on the selected radial product. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonStrongCentre newton_lower_label newton_trial_compression)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X x_sub)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- The fitted first temporal graph on the sheared opening. The neighbourhood
and graph price are simultaneous in the fitted label and incident vector. -/
theorem newton_kick_centre {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)
    {F : Factors S.core.fullSignedRealization} {pack : Packets S.core.fullSignedRealization}
    (R : RadialProduct.Data pack A F) (hFlat : R.upper.fit.flat = trial.trial.joint)
    {z : Label} (hc : smallData (QG.Geometry.einsteinChart c).radius z)
    (hpos : 0 < normAmp (energyData c z))
    (hSize : xNorm 6 (energyData c z) ≤ (newton_shear_margin c S.fit.region.a_pos).choose)
    (B : ℝ) {η : ℝ} (hη : 0 < η) :
    let pulse : Unitary completedHilbert completedHilbert := R.pulse.apply
    let flat : Spectral completedHilbert Four := R.upper.fit.flat
    ∃ ρ > (0:ℝ), ∃ J ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {f : Amp},
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 323) f) ≤ B → X 2 (toEnergy c f) →
      xNorm 2 (toEnergy c f - newtonStrongCentre c (energyData c z)) ≤ ρ →
      ∀ {v u : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/256:ℝ))) v = v → ‖v‖ ≤ 1 →
        ‖u - completedSectors.scaling L (completedSectors.displacement (L • f) v)‖ ≤
          2*L^(-(7/8):ℝ) →
        ∃ (t : ℝ) (g y : completedHilbert.E), |t - (QG.Geometry.einsteinChart c).energy z| ≤ η ∧
          ‖pulse u - g‖ ≤ J*L^(-(7/8):ℝ) ∧
          Graph (flat.mult fun p => ((p.1 - L*t : ℝ) : ℂ)) g y ∧
          ‖y‖ ≤ J*L^(1/8:ℝ) := by
  intro pulse flat
  let Y := newtonStrongCentre c (energyData c z)
  let q := (QG.Geometry.einsteinChart c).energy z
  obtain ⟨hY,hYpos⟩ := QG.Scalar.Laboratory.newton_shear_positive c (CarrierLabels.smoothLabels c z 2) hpos
  have hQ : ∀ p ∈ ({Y} : Set Amp), Amplitude p ∧ 0 < normAmp p := by
    rintro p (rfl : p = Y)
    exact ⟨(amplitude_norm_of_X hY).1,hYpos⟩
  have hCompact : IsCompact (ampLp '' {Y}) := by rw [image_singleton]; exact isCompact_singleton
  obtain ⟨r,hr,wick⟩ := newton_sheared_wick S.design trial.stages completedSectors rfl
    trial.controls trial.positive trial.unbounded trial.width trial.cost trial.margin
    hc hpos hSize B (show 0 < η/5 by positivity)
  obtain ⟨s,hs,dyads⟩ := newton_kick_dyads S.design trial.stages trial.controls trial.positive
    trial.unbounded completedSectors rfl trial.cost trial.bounds hQ hCompact
  obtain ⟨K,hK,cost⟩ := newton_trial_compression trial.trial
    (fun i => (trial.stages.support S.design i).1) (trial.stages.spatial S.design)
    (EinsteinStages.small c) (fun i => (trial.stages.support S.design i).2.mono
      (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))))
  rw [← hFlat] at cost
  obtain ⟨t₀,ht₀,J,hJ,compare⟩ := newton_kick_trial R completedSectors rfl trial.bounds
    (EinsteinStages.small c) hK cost hQ hCompact (add_nonneg (abs_nonneg q) hη.le)
  refine ⟨min r (min s t₀), lt_min hr (lt_min hs ht₀), J, hJ, ?_⟩
  filter_upwards [wick,dyads,compare,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1024)).eventually_ge_atTop B]
    with L scalar rows fit hL price f hf hw hB hx hNear v u hv hvN hFit
  have hA := (amplitude_norm_of_X hx).1
  have hDist : normAmp (toEnergy c f - Y) ≤ min s t₀ :=
    (amplitude_norm_of_X (x_sub hx hY)).2.trans (hNear.trans (min_le_right _ _))
  have h₂ := (newton_lower_label (by decide : 2 ≤ 323) hf (hw 323)).2.trans (hB.trans price)
  have h₁₇ := (newton_lower_label (by decide : 17 ≤ 323) hf (hw 323)).2.trans hB
  have hHigh : normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) :=
    (h₁₇.trans price).trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hScalar := scalar hf hw hx h₁₇ (hNear.trans (min_le_left _ _))
  obtain ⟨t,ht,residual⟩ := rows Y rfl hA (hDist.trans (min_le_left _ _))
    hf hw hHigh h₂ (by positivity : (0:ℝ) ≤ η/5) hScalar
  have ht' : |t-q| ≤ η := ht.trans_eq (by ring)
  have hT : |t| ≤ |q| + η := by
    have h := abs_sub_le t q 0
    rw [sub_zero,sub_zero] at h
    exact h.trans ((add_le_add ht' le_rfl).trans_eq (add_comm _ _))
  obtain ⟨g,y,hg,hy,hyN⟩ := fit Y rfl hA (hDist.trans (min_le_right _ _))
    hf hw h₂ hT hv hvN hFit (fun I hI hi => residual I hI hi hv hvN)
  exact ⟨t,g,y,ht',hg,hy,hyN⟩

end QG.Scalar.Fields
