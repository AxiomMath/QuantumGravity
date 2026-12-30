import QG.Scalar.Integration.LocalTests.RegisteredColourSeries
import QG.Scalar.Integration.LocalTests.RegisteredHiddenWord
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
import QG.Scalar.Scattering.Gram

/-! Uniform energy, count and norm bounds for finite hidden families. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open private energyProjection_bounded from QG.Scalar.Integration.LocalTests.RegisteredColourSeries
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private lowerClock_free_finiteCount lowerClock_free_boundedEnergy
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private number_preserves_energy from QG.Scalar.Scattering.PairComparison.PairCompression

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {visible : ℕ} {stage : ℕ → ℕ}
  {K : Bool → ℕ → ℕ → Op completedHilbert} {B : ℝ}

private theorem numberCut_finiteCount (c : Constants) (n : ℕ) (v : completedHilbert.E) :
    finiteCount (base c) n ((base c).F.number.P (Iic (n : ℝ)) v) := by
  let N : Spectrum completedHilbert := (base c).F.number
  change (N.P (Iic (n : ℝ)) * N.P (Iic (n : ℝ))) v = N.P (Iic (n : ℝ)) v
  rw [← N.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

private theorem hiddenWord_bounds (hB : 0 < B) {i : ℕ} {u : ℝ → completedHilbert.E}
    (hu : HiddenWord c visible stage K B i u) :
    (∃ d : ℝ, ∀ t, boundedEnergy (base c) d (u t)) ∧
      (∃ n, ∀ t, finiteCount (base c) n (u t)) ∧ (∃ C : ℝ, ∀ t, ‖u t‖ ≤ C) := by
  induction hu with
  | free v hv =>
    obtain ⟨n, d, hd, hn⟩ := hv
    exact ⟨⟨d, fun t => lowerClock_free_boundedEnergy t hd⟩,
      ⟨n, fun t => lowerClock_free_finiteCount t hn⟩,
      ⟨‖v‖, fun t => (free_norm (x := base c) t v).le⟩⟩
  | cut _ hA ih =>
    obtain ⟨⟨d, hd⟩, ⟨n, hn⟩, ⟨C, hC⟩⟩ := ih
    have hMeas := hA.measurable hB
    exact ⟨⟨d, fun t => energyProjection_bounded hMeas (hd t)⟩,
      ⟨n, fun t => outer_energy_project_finiteCount hMeas (hn t)⟩,
      ⟨C, fun t => ((fromSpectral (base c).F.energy).contract hMeas _).trans (hC t)⟩⟩
  | count _ n ih =>
    obtain ⟨⟨d, hd⟩, _, ⟨C, hC⟩⟩ := ih
    exact ⟨⟨d, fun t => number_preserves_energy n (hd t)⟩,
      ⟨n, fun _ => numberCut_finiteCount c n _⟩,
      ⟨C, fun t => ((fromSpectral (base c).F.number).contract measurableSet_Iic _).trans (hC t)⟩⟩
  | @act u _ b n ih =>
    obtain ⟨_, _, ⟨C, hC⟩⟩ := ih
    let T := hiddenLetter c visible stage (K b) i n
    let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    let D := outerVisibleCarrierProjection completedSectors c visible i stage
    let w (t : ℝ) := K b n i (D (N (u t)))
    refine ⟨⟨c.mass * (10^5 * r i), ?_⟩, ⟨n, ?_⟩, ⟨‖T‖ * C, ?_⟩⟩
    · intro t
      change boundedEnergy (base c) _ (N (D (w t)))
      exact number_preserves_energy n (visible_energy_cap c visible i stage (w t))
    · intro t
      change finiteCount (base c) n (N (D (w t)))
      exact numberCut_finiteCount c n (D (w t))
    · intro t
      exact (T.le_opNorm (u t)).trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg T))

/-- Each family in the hidden span has one energy ceiling, count cutoff
and norm bound, uniform over its real parameter. -/
theorem hidden_bounds (hB : 0 < B) (u : ℝ → completedHilbert.E)
    (hu : u ∈ hiddenFamilies c visible stage K B) :
    (∃ d : ℝ, ∀ t, boundedEnergy (base c) d (u t)) ∧
      (∃ n, ∀ t, finiteCount (base c) n (u t)) ∧ (∃ C : ℝ, ∀ t, ‖u t‖ ≤ C) := by
  unfold hiddenFamilies at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, _, hw⟩ := hu
    exact hiddenWord_bounds hB hw
  | zero =>
    let E : Op completedHilbert := (base c).F.energy.P (Iic 0)
    let N : Op completedHilbert := (base c).F.number.P (Iic ((0 : ℕ) : ℝ))
    exact ⟨⟨0, fun _ => E.map_zero⟩, ⟨0, fun _ => N.map_zero⟩,
      ⟨0, fun _ => by simp only [Pi.zero_apply, norm_zero, le_refl]⟩⟩
  | add u v _ _ hu hv =>
    obtain ⟨⟨du, hdu⟩, ⟨nu, hnu⟩, ⟨Cu, hCu⟩⟩ := hu
    obtain ⟨⟨dv, hdv⟩, ⟨nv, hnv⟩, ⟨Cv, hCv⟩⟩ := hv
    refine ⟨⟨max du dv, ?_⟩, ⟨max nu nv, ?_⟩, ⟨Cu + Cv, ?_⟩⟩
    · intro t
      let E : Op completedHilbert := (base c).F.energy.P (Iic (max du dv))
      have hU : E (u t) = u t := boundedEnergy_mono (le_max_left du dv) (hdu t)
      have hV : E (v t) = v t := boundedEnergy_mono (le_max_right du dv) (hdv t)
      change E (u t + v t) = u t + v t
      rw [map_add E, hU, hV]
    · intro t
      let N : Op completedHilbert := (base c).F.number.P (Iic ((max nu nv : ℕ) : ℝ))
      have hU : N (u t) = u t := finiteCount_mono (le_max_left nu nv) (hnu t)
      have hV : N (v t) = v t := finiteCount_mono (le_max_right nu nv) (hnv t)
      change N (u t + v t) = u t + v t
      rw [map_add N, hU, hV]
    · intro t
      exact (norm_add_le (u t) (v t)).trans (add_le_add (hCu t) (hCv t))
  | smul z u _ hu =>
    obtain ⟨⟨d, hd⟩, ⟨n, hn⟩, ⟨C, hC⟩⟩ := hu
    refine ⟨⟨d, ?_⟩, ⟨n, ?_⟩, ⟨‖z‖ * C, ?_⟩⟩
    · intro t
      let E : Op completedHilbert := (base c).F.energy.P (Iic d)
      change E (z • u t) = z • u t
      rw [map_smul E, show E (u t) = u t from hd t]
    · intro t
      let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
      change N (z • u t) = z • u t
      rw [map_smul N, show N (u t) = u t from hn t]
    · intro t
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg z)


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
