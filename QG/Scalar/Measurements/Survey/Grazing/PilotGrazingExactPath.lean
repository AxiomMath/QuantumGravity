import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingForcedPath
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRegisteredOrbit

/-! The exact tangent gives a zero-residual path, and forced paths have a uniform energy error. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Filter MeasureTheory ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingFlightInsertions

set_option autoImplicit false

open private grazingEnergyFlight_zero from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual
open private x_zero_iff from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointVelocitySynthesis
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart

theorem pilotGrazingExactPath {c : Constants} {F : Geometry.EinsteinFlow c}
    {z f : Amp} {T C : ℝ} (window : F.TangentInterval C z T)
    {N : ℕ} {b t₀ R M : ℝ} (hM : 1 ≤ M) (ht : t₀ ≤ T)
    (hf : AmpCore c f) (hEnergy : normAmp f ≤ M*pilotDecay N (-(9/8)))
    (hAmp : normAmp (toAmp c f) ≤ R) (hInv : Amplitude (toAmp c (toAmp c f)))
    (hInvBound : normAmp (toAmp c (toAmp c f)) ≤ M*pilotDecay N (-(9/8)))
    (hW : Amplitude (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)))
    (hWBound : normAmp (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)) ≤ M*pilotDecay N (-(9/4))) :
    PilotGrazingForcedPath F z N b t₀ R M f (F.tangent z f) 0 := by
  have hZeroBound : 0 ≤ M*pilotDecay N 6 :=
    mul_nonneg (zero_le_one.trans hM) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  refine ⟨hf, hEnergy, hAmp, hInv, hInvBound, hW, hWBound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (window.equation f hf.1 s (hs.le.trans ht)).1
  · exact fun _ _ m => x_zero m
  · intro m
    change ContinuousOn (fun _ : ℝ => coordinates m (0 : Amp)) _
    exact continuousOn_const
  · intro s hs m
    simpa only [Pi.zero_apply, coordinates_zero, add_zero] using
      (window.equation f hf.1 s (hs.le.trans ht)).2 m
  · rw [normAmp_congr ((window.initial f hf.1).sub EventuallyEq.rfl), sub_self, normAmp_zero]
    exact hZeroBound
  · intro s _
    simpa only [Pi.zero_apply, normAmp_zero] using hZeroBound

theorem pilotGrazingForcedEstimate {c : Constants} (F : Geometry.EinsteinFlow c)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∃ C ≥ (1:ℝ),
    ∀ {w : Label}, xNorm 6 (energyData c w) < cap →
    let z := energyData c w
    ∀ {f : Amp}, SmoothEnergy f → ∀ {v b : ℝ → Amp} {D ε : ℝ}, D ≤ τ → 0 ≤ ε →
    (∀ s, |s| < D → SmoothEnergy (v s)) → (∀ s, |s| < D → SmoothEnergy (b s)) →
    (∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-D) D)) →
    (∀ s, |s| < D → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
        coordinates m (b s)) s) →
    normAmp (v 0 - f) ≤ ε → (∀ s, |s| < D → normAmp (b s) ≤ ε) →
    ∀ t, |t| < D → normAmp (F.tangent z f t - v t) ≤ C*ε := by
  obtain ⟨d, A, δ, cap, W, hδ, hLong, hcap, hOrbit⟩ := pilotGrazing_orbitCap F hτ
  let C := A + Real.sqrt (Fintype.card Component) * (A*τ)
  have hA : 0 ≤ A := zero_le_one.trans W.bound
  have hC : 1 ≤ C := W.bound.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨cap, hcap, C, hC, ?_⟩
  intro w hw z f hf v b D ε hD hε hv hb hc hd hInitial hResidual t ht
  obtain ⟨hz, hzSize, hFlow⟩ := hOrbit w hw
  have hStrip : 4*D < F.time/δ :=
    (mul_le_mul_of_nonneg_left hD (by norm_num)).trans_lt hLong
  have hOrbitD (s : ℝ) (hs : |s| ≤ D) : xNorm 6 (F.flow z s) ≤ δ :=
    hFlow s (hs.trans hD)
  have hZero : |(0 : ℝ)| < D := abs_zero.le.trans_lt ((abs_nonneg t).trans_lt ht)
  have hSeg : uIcc 0 t ⊆ Ioo (-D) D :=
    ordConnected_Ioo.uIcc_subset (abs_lt.mp hZero) (abs_lt.mp ht)
  have hError := grazingEnergyFlight_forced_error F W hδ hStrip hz hzSize hOrbitD ht hf hv hb
    hc hd hInitial (fun s hs => hResidual s (abs_lt.mpr (hSeg hs)))
  have hFlight := grazingEnergyFlight_zero F W hδ hStrip hz hzSize hOrbitD ht.le hf
  rw [← normAmp_congr (EventuallyEq.rfl.sub hFlight)] at hError
  have hT : |t| ≤ F.time/δ := by linarith [abs_nonneg t]
  have hLeft : Amplitude (F.tangent z f t) :=
    (x_zero_iff _).1 (((W.interval hδ hz hzSize).equation f hf t hT).1 0)
  have hRight : Amplitude (v t) := (x_zero_iff _).1 (hv t ht 0)
  have hSym : normAmp (F.tangent z f t - v t) = normAmp (v t - F.tangent z f t) := by
    rw [← ampLp_norm (amplitude_sub hLeft hRight), ← ampLp_norm (amplitude_sub hRight hLeft),
      ampLp_sub hLeft hRight, ampLp_sub hRight hLeft, norm_sub_rev]
  calc
    normAmp (F.tangent z f t - v t) = normAmp (v t - F.tangent z f t) := hSym
    _ ≤ A*ε + Real.sqrt (Fintype.card Component) * (A*ε*|t|) := hError
    _ ≤ A*ε + Real.sqrt (Fintype.card Component) * (A*ε*τ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ht.le.trans hD) (mul_nonneg hA hε)) (Real.sqrt_nonneg _))
    _ = C*ε := by unfold C; ring

end QG.Scalar.Measurements.Stations
