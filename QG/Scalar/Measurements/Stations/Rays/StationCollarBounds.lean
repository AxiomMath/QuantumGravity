import QG.Scalar.Measurements.Stations.Rays.StationCutBounds
import QG.Scalar.Measurements.Stations.Rays.StationCollarDual
import QG.Scalar.Measurements.Stations.Rays.StationCollarTests

/-! Bounds, readings, and the compact commutator for the collar restriction. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry Fields QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {b d M K : ℝ} {hb : 0 < b} {a : Bool}
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}

local notation "Cut" => StationCutJoined hb a S P
local notation "V" => StationCutList d S P

theorem stationCollarBounds (hK : 1 ≤ K) (hM : 1 ≤ M)
    (X : Amp → V) (Y : Amp → Cut) (E : Cut → V) (test : V → Prop)
    (hX : ∀ f, Annular f → ‖X f‖ ≤ M * normAmp (toEnergy c f))
    (hY : ∀ f, Annular f → ‖Y f‖^2 ≤ K * ‖X f‖^2 ∧
      ∀ z, StationJoinedPlateau z → (X f).form (E z) = stationJoinedForm (Y f) z)
    (hE : ∀ z, StationJoinedPlateau z → ‖E z‖^2 ≤ K * ‖z‖^2 ∧ test (E z))
    (hPair : ∀ z, StationJoinedPlateau z → z.val.2 = 0 → ∀ v, StationJoinedPlateau v →
      (E z).form (E v) = stationJoinedForm z v)
    (u : V → Amp)
    (hu : ∀ z, test z → Amplitude (u z) ∧ Amplitude (toEnergy c (u z)) ∧
      normAmp (toEnergy c (u z)) ≤ M * ‖z‖ ∧
      ∀ f, Annular f → (X f).form z = -2 * (pairAmp f (u z)).im)
    (hCCR : ∀ z, test z → ∀ v, test v → -2 * (pairAmp (u z) (u v)).im = z.form v) :
    StationCutBounds c (M * Real.sqrt K) Y := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨?_, ?_, fun z => u (E z), ?_, ?_, ?_⟩
  · intro f hf
    have hNorm : ‖Y f‖ ≤ Real.sqrt K * ‖X f‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt hK₀]
      exact (hY f hf).1
    calc
      ‖Y f‖ ≤ Real.sqrt K * ‖X f‖ := hNorm
      _ ≤ Real.sqrt K * (M * normAmp (toEnergy c f)) :=
        mul_le_mul_of_nonneg_left (hX f hf) (Real.sqrt_nonneg _)
      _ = (M * Real.sqrt K) * normAmp (toEnergy c f) := by ring
  · intro f hf z hz
    have hDual := stationCollarDual c u (fun f v => (X f).form v) test
      (fun v hv => (hu v hv).2) f hf (E z) (hE z hz).2
    rw [← (hY _ (stationAnnularEnergy c hf)).2 z hz]
    exact stationCollarPrice hK₀ hM₀ (hE z hz).1 (Real.sqrt_nonneg _) hDual
  · intro z hz
    exact (hu (E z) (hE z hz.plateau).2).1
  · intro z hz f hf
    rw [← (hY f hf).2 z hz.plateau]
    exact (hu (E z) (hE z hz.plateau).2).2.2.2 f hf
  · intro z hz hz₀ v hv
    rw [hCCR (E z) (hE z hz.plateau).2 (E v) (hE v hv.plateau).2,
      hPair z hz.plateau hz₀ v hv.plateau]

end QG.Scalar.Measurements.Stations
