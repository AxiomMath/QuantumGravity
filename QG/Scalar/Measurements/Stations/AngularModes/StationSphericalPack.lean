import QG.Scalar.Measurements.Stations.AngularModes.StationDegreeTensor

/-! Packing and unpacking the canonical finite angular band witness. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical.StationPlacement Canonical.StationSources
open private StationBandIndex stationBandMode from QG.Scalar.Measurements.Stations.AngularModes.StationDegreeTensor
open private bandApproximation from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram

set_option autoImplicit false

private theorem stationSpherical_band_apply (A : Annulus)
    (c : (l : ℕ) → Fin (2*l+1) → ℝ → ℂ) (p : Space3) :
    bandApproximation modes A c p =
      ∑ j : StationBandIndex A, fun i =>
        c j.1.val j.2 ‖p‖ * (BH.angularFiber modes (stationBandMode A j) (direction p) i : ℂ) := by
  funext i
  rw [Finset.sum_apply, Fintype.sum_sigma]
  cases i <;> simp [bandApproximation, BH.angularFiber, stationBandMode]

/-- Absorbing one power of radius into each radial profile gives the same
amplitude as the canonical band witness almost everywhere. -/
theorem stationSpherical_unpack (A : Annulus)
    (c : (l : ℕ) → Fin (2*l+1) → ℝ → ℂ) :
    bandApproximation modes A c =ᵐ[volume]
      ∑ j : StationBandIndex A, BH.mode modes (stationBandMode A j)
        ((Ioi (0:ℝ)).indicator (fun r => (r:ℂ) * c j.1.val j.2 r)) := by
  filter_upwards [Measure.ae_ne volume (0 : Space3)] with p hp
  have hPos : ‖p‖ ∈ Ioi (0:ℝ) := norm_pos_iff.mpr hp
  have hNe : (‖p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  rw [stationSpherical_band_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  funext i
  change c j.1.val j.2 ‖p‖ * (BH.angularFiber modes (stationBandMode A j) (direction p) i : ℂ) =
    ((Ioi (0:ℝ)).indicator (fun r => (r:ℂ) * c j.1.val j.2 r) ‖p‖) *
      (BH.angularFiber modes (stationBandMode A j) (direction p) i : ℂ) / (‖p‖ : ℂ)
  rw [Set.indicator_of_mem hPos, mul_assoc, mul_div_cancel_left₀ _ hNe]

/-- A finite sum of amplitudes with arbitrary radial representatives is
represented by the same canonical band witness. -/
theorem stationSpherical_pack (A : Annulus) (f : StationBandIndex A → Amp)
    (h : ∀ j, ∃ r : ℝ → ℂ, f j =ᵐ[volume] fun p i =>
      r ‖p‖ * (BH.angularFiber modes (stationBandMode A j) (direction p) i : ℂ)) :
    ∃ c, (∑ j, f j) =ᵐ[volume] bandApproximation modes A c := by
  classical
  choose r hr using h
  let c (l : ℕ) (i : Fin (2*l+1)) : ℝ → ℂ :=
    if hl : l ∈ A.band then r ⟨⟨l,hl⟩,i⟩ else 0
  refine ⟨c, ?_⟩
  filter_upwards [ae_all_iff.mpr hr] with p hp
  rw [Finset.sum_apply, stationSpherical_band_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hCoeff : c j.1.val j.2 = r j := by
    rcases j with ⟨l,i⟩
    exact dite_eq_left l.property
  rw [hCoeff]
  exact hp j

end QG.Scalar.Measurements.Stations
