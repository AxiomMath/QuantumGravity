import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthProjection
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalCoeff
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalPack
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalMapMode

/-! The literal pilot tail travels through a rotation-equivariant real map.
No regularity of the radial coefficient witnesses is required. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Barriers (modes aperture_mode_valid)
open Canonical.StationSources
open QG.Scalar.Geometry (boundedReal_congr)
open Geometry.DifferenceProof (mapValid normCongr amplitudeSum)
open private StationBandIndex stationBandMode from QG.Scalar.Measurements.Stations.AngularModes.StationDegreeTensor
open private bandApproximation from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {A : Annulus} {f : Amp} {K ε : ℝ}

private theorem stationSpherical_terms (A : Annulus)
    (c : (l : ℕ) → Fin (2*l+1) → ℝ → ℂ) (hc : Amplitude (bandApproximation modes A c)) :
    ∃ v : StationBandIndex A → ℝ → ℂ, (∀ j, MemLp (v j) 2 volume) ∧
      bandApproximation modes A c =ᵐ[volume]
        ∑ j, BH.mode modes (stationBandMode A j) (v j) :=
  ⟨fun j => (Ioi (0:ℝ)).indicator (fun r => (r:ℂ) * c j.1.val j.2 r),
    stationSpherical_coeff A c hc,stationSpherical_unpack A c⟩

/-- The return preserves the exact canonical band witness up to the operator norm. -/
theorem StationRotationMap.angularTail {T : Amp → Amp} (hT : StationRotationMap T)
    (hK : 0 ≤ K) (hBound : ∀ a, Amplitude a → normAmp (T a) ≤ K * normAmp a)
    (h : angularTail modes ε A f) : angularTail modes (K*ε) A (T f) := by
  obtain ⟨c,hc,hd,he⟩ := h
  obtain ⟨v,hv,hEq⟩ := stationSpherical_terms A c hc
  let x (j) := BH.mode modes (stationBandMode A j) (v j)
  have hx : ∀ j, Amplitude (x j) := fun j => aperture_mode_valid modes _ (hv j)
  have hMap := stationSpherical_map_sum hT.1 x hx (fun _ => 1)
  simp only [one_smul] at hMap
  obtain ⟨d,hSum⟩ := stationSpherical_pack A (fun j => T (x j))
    (fun j => stationSpherical_map_mode hT.1 hT.2 _ rfl (hv j))
  have hRep : T (bandApproximation modes A c) =ᵐ[volume] bandApproximation modes A d :=
    (boundedReal_congr hT.1 hc hMap.1 hEq).trans (hMap.2.trans hSum)
  have hDiff := (Filter.EventuallyEq.rfl (f := T f)).sub hRep
  obtain ⟨hValid,hError⟩ := hT.difference hK hBound hc hd he
  exact ⟨d,amplitude_of_ae_eq (mapValid hT.1 hc) hRep,
    amplitude_of_ae_eq hValid hDiff,(normCongr hDiff).symm.trans_le hError⟩

private theorem stationSpherical_mode_mem (B : StationAzimuthBasis modes)
    {j : ModeIndex} (hj : j.degree ∈ A.band) {v : ℝ → ℂ} (hv : MemLp v 2 volume) :
    ampLp (BH.mode modes j v) ∈ B.space A.band univ := by
  let x (i : Fin (2*j.degree+1)) := BH.mode modes {j with component := i} v
  have hx : StationAngularFamily modes j.degree x := by
    refine ⟨fun _ => aperture_mode_valid modes _ hv,?_⟩
    intro i R
    exact Filter.EventuallyEq.of_eq (by
      simpa only [rotationInv,LinearIsometryEquiv.symm_symm,x] using
        stationSpherical_mode modes (rotationInv R) {j with component := i} v)
  let z (i : Fin (2*j.degree+1)) := if i = j.component then (1:ℝ) else 0
  have hz : (B.project univ j.degree).mulVec z = z := by
    simp only [StationAzimuthBasis.project,stationAzimuthProject,mem_univ,ite_true,
      Matrix.diagonal_one,Matrix.mul_one,B.cols,Matrix.one_mulVec]
  have he : ∑ i, z i • x i = BH.mode modes j v := by simp [z,ite_smul,x]
  exact he ▸ B.space_mem hj hx hz

/-- The closed complex space for a pilot retains every axial frequency
in its own degree annulus. -/
theorem StationAzimuthBasis.angularTail (B : StationAzimuthBasis modes)
    (h : angularTail modes ε A f) :
    ‖ampLp f - (B.space A.band univ).starProjection (ampLp f)‖ ≤ ε := by
  obtain ⟨c,hc,hd,he⟩ := h
  obtain ⟨v,hv,hEq⟩ := stationSpherical_terms A c hc
  let x (j) := BH.mode modes (stationBandMode A j) (v j)
  have hx : ∀ j, Amplitude (x j) := fun j => aperture_mode_valid modes _ (hv j)
  refine (B.distance hc hd ?_).trans he
  rw [ampLp_congr hc (amplitudeSum Finset.univ (fun j _ => hx j)) hEq,ampLp_sum _ _ hx]
  exact Submodule.sum_mem _ fun j _ =>
    stationSpherical_mode_mem B (j := stationBandMode A j) j.1.property (hv j)

end QG.Scalar.Measurements.Stations
