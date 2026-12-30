import QG.Scalar.Integration.Propagation.RegisteredSignedFrame
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration

/-! Signed continuation tests for the selected Newton field maps. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson QG.Scalar.Integration Scattering Scattering.AnnularFrame Scattering.ParticleCalibration
open RegisteredContinuation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Choose the upper frame using the field maps and the additional continuations
at each layer. The signed tests hold for every whole-word prefix. -/
theorem newton_word_frame {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    (regular V B K O E : FactorMap (elementaryBoundary c))
    (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces N length : ℕ → ℕ)
    (hExtra : ∀ i, PrecompactUnitaryFamily (extra i))
    {massFloor : ℝ} (hm : S.mesh.B < massFloor) (hh : S.mesh.B < S.design.windows.high)
    (layer : ℕ) (hl : 0 < layer) (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high) :
    ∃ U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve),
    ∃ hU : U.fit = S.fit,
      let F := RadialRegistration.family cal.particle (RadialRegistration.factor S.core (S.bounds U hU))
        regular V B K O E
      let G := U.frame
      G.massFloor = massFloor ∧ G.high = S.design.windows.high ∧
      G.injection.profile.firstLayer = layer ∧
      (∀ i k : ℕ, ContDiff ℝ k (G.injection.profile.wave i)) ∧
      (∃ D, G.Qa = fittedPolynomialProjection S.fit massFloor S.design.windows.high D) ∧
      G.Jw * G.Qa = (physicalSourceInjection G (trialPhysicalLogCutoff c)).map * G.Qa ∧
      FrameTests S budget (fun i => fieldUnits F ∪ extra i) pieces N length σ
        (einsteinTable c ℓ hℓ) U massFloor := by
  -- The signed field units are independent of the radial slot.
  let preliminary := RadialRegistration.family cal.particle cal.particle regular V B K O E
  let menu := fieldUnits preliminary
  have finite : menu.Finite := fieldUnits_finite preliminary
  let whole := fun i => menu ∪ extra i
  have compact : ∀ i, PrecompactUnitaryFamily (whole i) :=
    fun i => PrecompactUnitaryFamily.union
      (fun _ => (finite.image _).isCompact.totallyBounded) (hExtra i)
  let table := einsteinTable c ℓ hℓ
  obtain ⟨U, _, hU, mass, high, first, smooth, poly, injection, source, boost⟩ :=
    RegisteredContinuation.exists_factor S σ table budget whole pieces N length compact hm hh
      layer hl hStart
  refine ⟨U, hU, mass, high, first, smooth, poly, injection, ?_⟩
  have hMenu : fieldUnits (RadialRegistration.family cal.particle
      (RadialRegistration.factor S.core (S.bounds U hU)) regular V B K O E) = menu := rfl
  rw [hMenu]
  refine ⟨source, ?_⟩
  intro a ha i b k v hk hv z
  obtain ⟨w, _, prefixes, member⟩ := signed_prefix S σ table budget whole pieces N length a ha
  refine ⟨fun j hi => source j _ (member j i hi b k v hk hv), ?_⟩
  intro e he u hu
  have h := boost i e he u hu k hk w b v hv
  dsimp only at h
  erw [prefixes i b k v] at h
  exact h

end QG.Scalar.Laboratory
