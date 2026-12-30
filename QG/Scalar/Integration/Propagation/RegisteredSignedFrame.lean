import QG.Scalar.Integration.Propagation.RegisteredFieldMenu
import QG.Scalar.Integration.Calibration.RegisteredSelectedWaves
import QG.Scalar.Integration.Propagation.RegisteredSignedPrefix

/-! The real field factors in the signed reference and site lists of `sp:I:qu:frames`. The
menu is fixed before choosing either the upper annuli or the projection on the fitted side.
-/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Integration

open ScalarModel Witness Boson Scattering Scattering.AnnularFrame Scattering.ParticleCalibration
open RegisteredContinuation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    (budget : ℕ → ℝ≥0) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces N length : ℕ → ℕ)

local notation "X" => S.core.fullSignedRealization
local notation "Y" => S.fit.map.trans S.low.apply
local notation "V₀" => physicalReserveData X S.blocks (trialPhysicalLogCutoff c) S.reserve

/-- The cuts follow whole letters. Each prefix is tested on the
original input for the boost, and on its fitted image for every
adjacent cell. The two inequalities use the respective layer indices. -/
def RegisteredContinuation.FrameTests (σ : ℝ) (T : Table c)
    (U : Canonical.UpperClock.Data S.design V₀) (massFloor : ℝ) : Prop :=
  let ops := factors S σ T budget extra pieces
  let K := stock S σ T budget extra pieces N
  let G := U.frame
  let W := G.injection.profile
  let high := S.design.windows.high
  (∀ j u, u ∈ fittedContinuationList S.fit j length (letter ops) K →
    ‖fittedSourceCut S.fit massFloor high j u -
      Canonical.RadialDelay.cellProjection X S.mesh j (G.Qa u)‖ <
        Real.exp (-((2 : ℝ)^fittedCellLayer S.mesh j))) ∧
  ∀ (a : ℕ → Bool → ℕ → Unitary completedHilbert completedHilbert),
    (∀ i b k, a i b k ∈ ops i) → ∀ i b k v, k ≤ length i → v ∈ K i b →
    let z := compressedContinuationPrefix X i (fun b (_ : Unit) l => unitaryOp (a i b l)) b () k v
    (∀ j, i ∈ fittedCellLayers S.mesh j →
      ‖fittedSourceCut S.fit massFloor high j (S.fit.map z) -
        Canonical.RadialDelay.cellProjection X S.mesh j (G.Qa (S.fit.map z))‖ <
          Real.exp (-((2 : ℝ)^fittedCellLayer S.mesh j))) ∧
    (∀ (e : ℝ), e ∈ Ico ((2 : ℝ)^i) (2^(i+1)) →
      ∀ u, W.atEnergy e u ≠ 0 →
        ‖(((Y).trans ((X).F.boost (rotationlessBoost u))).trans (Y).symm).symm z - z‖ <
          Real.exp (-((2 : ℝ)^i)))

variable {n : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched n} {O : RegisteredReserveInputs (.marked T)}

/-- Use the actual clock rotation, final, stopped and relative maps of
the selected bank. Extra compact families may vary with the layer. -/
theorem Marked.Opening.signed_frame (M : Marked.Opening O) (H : M.Bounds)
    (regular placement : FactorMap (elementaryBoundary c))
    (hExtra : ∀ i, PrecompactUnitaryFamily (extra i))
    {massFloor : ℝ} (hm : S.mesh.B < massFloor) (hh : S.mesh.B < S.design.windows.high)
    (layer : ℕ) (hl : 0 < layer) (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high) :
    ∃ U : Canonical.UpperClock.Data S.design V₀, ∃ hU : U.fit = S.fit,
      let F := M.family H (calibratedPrincipal S cal (S.bounds U hU) regular placement)
      let G := U.frame
      G.massFloor = massFloor ∧ G.high = S.design.windows.high ∧
      G.injection.profile.firstLayer = layer ∧
      (∀ i k : ℕ, ContDiff ℝ k (G.injection.profile.wave i)) ∧
      (∃ D, G.Qa = fittedPolynomialProjection S.fit massFloor S.design.windows.high D) ∧
      G.Jw * G.Qa = (physicalSourceInjection G (trialPhysicalLogCutoff c)).map * G.Qa ∧
      FrameTests S budget (fun i => fieldUnits F ∪ extra i) pieces N length σ
        (einsteinTable c ℓ hℓ) U massFloor := by
  obtain ⟨menu, finite, fixed⟩ := M.fieldMenu H cal.particle regular placement
  let whole := fun i => menu ∪ extra i
  have compact : ∀ i, PrecompactUnitaryFamily (whole i) :=
    fun i => PrecompactUnitaryFamily.union
      (fun _ => (finite.image _).isCompact.totallyBounded) (hExtra i)
  let table := einsteinTable c ℓ hℓ
  obtain ⟨U, _, hU, mass, high, first, smooth, poly, injection, source, boost⟩ :=
    RegisteredContinuation.exists_factor S σ table budget whole pieces N length compact hm hh
      layer hl hStart
  refine ⟨U, hU, mass, high, first, smooth, poly, injection, ?_⟩
  have hMenu : fieldUnits
      (M.family H (calibratedPrincipal S cal (S.bounds U hU) regular placement)) = menu :=
    fixed (RadialRegistration.factor S.core (S.bounds U hU))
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

end QG.Scalar.Integration
