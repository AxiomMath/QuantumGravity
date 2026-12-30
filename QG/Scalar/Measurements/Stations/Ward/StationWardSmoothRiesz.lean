import QG.Scalar.Measurements.Stations.Ward.StationWardRiesz
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Measurements.Area.Modular.AreaInverse
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Weighted annular bounds give a smooth physical representative. -/

open MeasureTheory QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory (amplitude_eq_of_annular_im)
open private annular_xWeight annular_weight_away bracket_pos bracket_contDiff
  from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private bracket_ge_one from QG.Scalar.Measurements.Area.Modular.AreaInverse
open private weighted_amp_of_bound weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

/-- A bound after one bracket weight supplies a representative of
that order. The screen used to prove the bound can depend on m. -/
theorem stationWardOrderRiesz {L : Amp → ℝ}
    (lin : ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
      L (f + t • g) = L f + t * L g)
    (m : ℕ) (price : ∃ K ≥ (0:ℝ), ∀ f, Annular f →
      |L (xWeight m f)| ≤ K * normAmp f) :
    ∃ a : Amp, Amplitude a ∧ X m a ∧
      ∀ f, Annular f → L f = 2 * (pairAmp f a).im := by
  have represent :
      ∃ a : Amp, Amplitude a ∧ ∀ f, Annular f → L (xWeight m f) = 2 * (pairAmp f a).im := by
    obtain ⟨K, hK, bound⟩ := price
    refine stationWardRiesz (L := fun f => L (xWeight m f)) ?_ hK bound
    intro f hf g hg t
    have he : xWeight m (f + t • g) = xWeight m f + t • xWeight m g := by
      funext k
      simp only [xWeight, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add,
        smul_comm (bracket k ^ m) t]
    rw [he]
    exact lin _ (annular_xWeight hf m) _ (annular_xWeight hg m) t
  obtain ⟨b, hb, hMoment⟩ := represent
  let w (k : Space3) : ℝ := (bracket k ^ m)⁻¹
  have hw (n : ℕ) : ContDiff ℝ n w :=
    ((bracket_contDiff n).pow m).inv fun k => pow_ne_zero m (bracket_pos k).ne'
  have hUndo (f : Amp) : xWeight m (weightedAmp f w) = f := by
    funext k
    exact smul_inv_smul₀ (pow_ne_zero m (bracket_pos k).ne') (f k)
  have hbUndo : Amplitude (weightedAmp b w) := by
    refine weighted_amp_of_bound hb (hw 0).continuous.measurable zero_le_one (fun k => ?_)
    change |(bracket k ^ m)⁻¹| ≤ 1
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (bracket_pos k).le m))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one k))
  refine ⟨weightedAmp b w, hbUndo, by rwa [X, hUndo], ?_⟩
  intro f hf
  have hfUndo := annular_weight_away hf (w := w) fun n _ _ => (hw n).contDiffAt
  have h := hMoment (weightedAmp f w) hfUndo
  rwa [hUndo, weighted_amp_pair] at h

/-- Imaginary annular readings determine a single amplitude at all
orders, even for independently chosen representatives. -/
theorem stationWardSmoothOfOrders {L : Amp → ℝ}
    (orders : ∀ m : ℕ, ∃ a : Amp, Amplitude a ∧ X m a ∧
      ∀ f, Annular f → L f = 2 * (pairAmp f a).im) :
    ∃ a : Amp, Amplitude a ∧ SmoothEnergy a ∧
      ∀ f, Annular f → L f = 2 * (pairAmp f a).im := by
  obtain ⟨a, ha, _, hRead⟩ := orders 0
  refine ⟨a, ha, ?_, hRead⟩
  intro m
  obtain ⟨b, hb, hm, hMoment⟩ := orders m
  have hEq : a =ᵐ[volume] b := by
    apply amplitude_eq_of_annular_im ha hb
    intro f hf
    linarith only [hRead f hf, hMoment f hf]
  have hWeighted : xWeight m a =ᵐ[volume] xWeight m b := by
    filter_upwards [hEq] with k hk
    exact congrArg ((bracket k ^ m) • ·) hk
  change Amplitude (xWeight m a)
  refine ⟨fun i => (memLp_congr_ae (hWeighted.fun_comp fun v => v i)).mpr (hm.1 i), ?_⟩
  filter_upwards [hWeighted, hm.2] with k hk hScreen
  rwa [hk]

theorem stationWardSmoothRiesz {L : Amp → ℝ}
    (lin : ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
      L (f + t • g) = L f + t * L g)
    (price : ∀ m : ℕ, ∃ K ≥ (0:ℝ), ∀ f, Annular f →
      |L (xWeight m f)| ≤ K * normAmp f) :
    ∃ a : Amp, Amplitude a ∧ SmoothEnergy a ∧
      ∀ f, Annular f → L f = 2 * (pairAmp f a).im :=
  stationWardSmoothOfOrders fun m => stationWardOrderRiesz lin m (price m)

end QG.Scalar.Measurements.Stations
