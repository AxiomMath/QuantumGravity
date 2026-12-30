import QG.Scalar.Fields.Flight.Grazing.FlightGrazingProfile
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingForcedPath

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private norm_congr from QG.Scalar.Geometry.Flow.Composition
open private physical_eq from QG.Scalar.Geometry.Flow.EinsteinTransport

theorem flight_frame_exact {c : Constants} (F : EinsteinFlow c) {z f : Amp} {A T D : ℝ}
    (h : F.TangentInterval A z T) (hD : D ≤ T) (hf : AmpCore c f) :
    (∀ (t κ ε : ℝ), 0 ≤ ε → FlightGrazingResidual F z f (F.tangent z f) D t κ ε) ∧
    ∀ {N : ℕ} {b d R M : ℝ}, 0 < N → d ≤ D → 0 ≤ M →
      normAmp f ≤ M*pilotDecay N (-(9/8)) → normAmp (toAmp c f) ≤ R →
      Amplitude (toAmp c (toAmp c f)) → normAmp (toAmp c (toAmp c f)) ≤ M*pilotDecay N (-(9/8)) →
      Amplitude (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)) →
      normAmp (weightedAmp (toAmp c f) (fun k => 1+b*‖k‖)) ≤ M*pilotDecay N (-(9/4)) →
      PilotGrazingForcedPath F z N b d R M f (F.tangent z f) (fun _ => 0) := by

  let v := F.tangent z f
  have hZero : toAmp c (0 : Amp) = 0 := by
    funext k
    exact smul_zero _
  have hCoreZero : AmpCore c (0 : Amp) := ⟨x_zero, hZero.symm ▸ zero_amplitude⟩
  have hInitial : v 0 - f =ᵐ[volume] 0 :=
    (h.initial f hf.1).mono fun _ hk => sub_eq_zero.mpr hk
  have hInitialEnergy : normAmp (v 0 - f) = 0 := (norm_congr hInitial).trans normAmp_zero
  have hInitialAmplitude : normAmp (toAmp c (v 0 - f)) = 0 := by
    rw [norm_congr (physical_eq c hInitial), hZero, normAmp_zero]
  have hTangent := h.equation f hf.1
  have hEquation (s : ℝ) (hs : |s| < D) (m : ℕ) :
      HasDerivAt (coordinates m ∘ v)
        (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
          coordinates m 0) s := by
    simpa only [coordinates_zero, add_zero] using (hTangent s (hs.le.trans hD)).2 m
  have hContinuous (S : ℝ) (m : ℕ) :
      ContinuousOn (coordinates m ∘ (fun _ : ℝ => (0 : Amp))) (Ioo (-S) S) :=
    continuousOn_const
  constructor
  · intro t κ ε hε
    refine ⟨hf, fun s hs => ((h.physical hf).1 s (hs.le.trans hD)).1,
      fun _ => 0, fun _ _ => hCoreZero, hContinuous D, hEquation,
      hInitialAmplitude.le.trans hε, ?_, ?_⟩
    · rw [hInitialEnergy]
      exact mul_nonneg hε (Real.sqrt_nonneg _)
    · intro s hs
      rw [hZero, normAmp_zero]
      exact ⟨hε, mul_nonneg hε (Real.sqrt_nonneg _)⟩
  · intro N b d R M hN hd hM hEnergy hAmplitude hInverse hInverseBound hWeighted hWeightedBound
    have hResidual : 0 ≤ M * pilotDecay N 6 := mul_nonneg hM (pilotDecay_pos hN _).le
    exact {
      core := hf
      energy := hEnergy
      amplitude := hAmplitude
      inverse := hInverse
      inverseBound := hInverseBound
      weighted := hWeighted
      weightedBound := hWeightedBound
      smooth := fun s hs => (hTangent s ((hs.trans_le hd).le.trans hD)).1
      forceSmooth := fun _ _ => x_zero
      continuous := hContinuous d
      equation := fun s hs => hEquation s (hs.trans_le hd)
      initial := hInitialEnergy.le.trans hResidual
      residual := fun _ _ => normAmp_zero.le.trans hResidual }

end QG.Scalar.Fields
