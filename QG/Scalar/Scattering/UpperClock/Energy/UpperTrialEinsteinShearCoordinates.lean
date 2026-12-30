import QG.Scalar.Geometry.Dirichlet.PhaseRiesz
import QG.Boson.LabelShift

/-! The white commuting input and conjugate configuration output in the
completed strong energy chart. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open private coordinates_weighted_ae frameCoordinates frameCoordinates_ae freeSpace_screen
  from QG.Scalar.Geometry.Dirichlet.PhaseRiesz

private def trialProjectedFrame : Phase →L[ℝ] RealFrameAmbient :=
  (frameCoordinates.restrictScalars ℝ).comp freeProjection

private theorem trialProjectedFrame_valid (p : Phase) :
    Amplitude (frameRep (trialProjectedFrame p)) := by
  refine ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp _, ?_⟩
  filter_upwards [frameCoordinates_ae (freeProjection p),
    freeSpace_screen (freeProjection_mem p)] with k hp hs
  change Screen k (frameRep (frameCoordinates (freeProjection p)) k)
  rwa [hp]

/-- The original real commuting projection, expressed on strong coordinates.
The free projection supplies a bounded extension to every phase column. -/
def trialStrongWhiteInput : Phase →L[ℝ] realFrameSpace := by
  let f (p : Phase) := frameRep (trialProjectedFrame p)
  let L : Phase →ₗ[ℝ] realFrameSpace :=
    { toFun := fun p => shift (f p)
      map_add' := fun p q => by
        have he : f (p + q) =ᵐ[volume] f p + f q := by
          simpa only [f, map_add] using frameRep_add (trialProjectedFrame p) (trialProjectedFrame q)
        exact (shift_congr (trialProjectedFrame_valid _)
          (amplitude_add (trialProjectedFrame_valid _) (trialProjectedFrame_valid _)) he).trans
          (shift_add (trialProjectedFrame_valid _) (trialProjectedFrame_valid _))
      map_smul' := fun t p => by
        have he : f (t • p) =ᵐ[volume] (t : ℂ) • f p := by
          change frameRep (trialProjectedFrame (t • p)) =ᵐ[volume]
            (t : ℂ) • frameRep (trialProjectedFrame p)
          rw [map_smul]
          exact frameRep_smul (t : ℂ) (trialProjectedFrame p)
        exact (shift_congr (trialProjectedFrame_valid _)
          (amplitude_smul _ (trialProjectedFrame_valid _)) he).trans
          (shift_smul t (trialProjectedFrame_valid _)) }
  refine L.mkContinuous (2 * ‖trialProjectedFrame‖) fun p => ?_
  have he : ampLp (f p) = trialProjectedFrame p :=
    frameRep_ext (frameRep_ampLp (trialProjectedFrame_valid p))
  change ‖shift (f p)‖ ≤ _
  calc
    _ ≤ 2 * normAmp (f p) := shift_bound (trialProjectedFrame_valid p)
    _ = 2 * ‖trialProjectedFrame p‖ := by rw [← he, ampLp_norm (trialProjectedFrame_valid p)]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (trialProjectedFrame.le_opNorm p) (by norm_num)

theorem trialStrongWhiteInput_coordinates {y : Amp} (hy : X 2 y) :
    trialStrongWhiteInput (coordinates 2 y) = shift (xWeight 2 y) := by
  change shift (frameRep (trialProjectedFrame (coordinates 2 y))) = _
  apply shift_congr (trialProjectedFrame_valid _) hy
  change frameRep (frameCoordinates (freeProjection (coordinates 2 y))) =ᵐ[volume] _
  rw [freeProjection_eq hy]
  exact (frameCoordinates_ae (coordinates 2 y)).trans (coordinates_weighted_ae hy)

private def configurationPhase (a : Component) : RealFrameAmbient →L[ℂ]
    Lp ℂ 2 (volume : Measure Space3) :=
  (if a = sc then -Complex.I else 1) •
    (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).compLpL 2 volume

/-- Read the conjugate configuration in the componentwise phase chart. -/
def trialConfigurationCoordinates : realFrameSpace →L[ℝ] Phase :=
  ContinuousLinearMap.pi fun a =>
    (configurationPhase a).restrictScalars ℝ ∘L realFrameSpace.subtypeL

theorem trialConfigurationCoordinates_ae (w : realFrameSpace) (a : Component) :
    ⇑(trialConfigurationCoordinates w a) =ᵐ[volume] fun k => configuration w k a := by
  let P := (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a)
  let z := if a = sc then -Complex.I else 1
  change ⇑(z • P.compLpL 2 volume (w : RealFrameAmbient)) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul z (P.compLpL 2 volume (w : RealFrameAmbient)),
    P.coeFn_compLpL (w : RealFrameAmbient)] with k hk hp
  rw [hk]
  change z * (P.compLpL 2 volume (w : RealFrameAmbient)) k = _
  rw [hp]
  by_cases ha : a = sc <;> simp [z, P, configuration, undoScalar, ha, frameRep]

/-- Undo the order-two weight in the physical energy amplitude. -/
def trialEnergyConfiguration (w : realFrameSpace) : Amp :=
  weightedAmp (configuration w) fun k => (bracket k ^ 2)⁻¹

private theorem trialEnergyConfiguration_weight (w : realFrameSpace) :
    xWeight 2 (trialEnergyConfiguration w) = configuration w := by
  funext k
  have h : 0 < bracket k := by unfold bracket; positivity
  simp only [trialEnergyConfiguration, xWeight, weightedAmp, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ h.ne'), one_smul]

theorem trialEnergyConfiguration_X (w : realFrameSpace) : X 2 (trialEnergyConfiguration w) := by
  unfold X
  rw [trialEnergyConfiguration_weight]
  exact config_valid w

theorem trialEnergyConfiguration_coordinates (w : realFrameSpace) :
    coordinates 2 (trialEnergyConfiguration w) = trialConfigurationCoordinates w := by
  funext a
  apply Lp.ext
  filter_upwards [coordinates_weighted_ae (trialEnergyConfiguration_X w),
    trialConfigurationCoordinates_ae w a] with k hk hp
  rw [hp, ← trialEnergyConfiguration_weight]
  exact congrFun hk a

theorem trialShearCoordinates_sub {u v : Amp} (hu : X 2 u) (hv : X 2 v) :
    X 2 (u - v) ∧ coordinates 2 (u - v) = coordinates 2 u - coordinates 2 v := by
  have he : xWeight 2 (u - v) = xWeight 2 u - xWeight 2 v := by
    funext k
    exact smul_sub _ _ _
  have hsub : X 2 (u - v) := by
    unfold X
    rw [he]
    exact amplitude_sub hu hv
  refine ⟨hsub, funext fun a => Lp.ext ?_⟩
  filter_upwards [coordinates_weighted_ae hu, coordinates_weighted_ae hv,
    coordinates_weighted_ae hsub, Lp.coeFn_sub (coordinates 2 u a) (coordinates 2 v a)]
    with k hku hkv hks hk
  change coordinates 2 (u - v) a k = (coordinates 2 u a - coordinates 2 v a) k
  rw [hk]
  change coordinates 2 (u - v) a k = coordinates 2 u a k - coordinates 2 v a k
  rw [congrFun hku a, congrFun hkv a, congrFun hks a, he]
  rfl

end QG.Scalar.Scattering
