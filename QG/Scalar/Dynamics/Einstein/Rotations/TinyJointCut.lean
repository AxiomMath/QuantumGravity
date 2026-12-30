import QG.Scalar.Dynamics.Einstein.Rotations.TinyFloor
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling
import QG.Scalar.Scattering.RadialRegistration
import QG.Boson.Scale

/-! Joint spectral cut of a comoving input, before either physical colour. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

set_option autoImplicit false

/-- Both lab cutoffs are on the same column. Their joint complement costs
only the twenty-fourth comoving power, independent of the launch strength. -/
theorem tiny_joint_cut (c : Constants) {L : ℝ} (hL : 1 ≤ L)
    {v z : completedHilbert.E}
    (hz : Graph ((completedSectors.jointEnergy c.hbar 1).power 24) v z) :
    let R := L^(1/32 : ℝ)
    let m := ⌈R⌉₊
    let V := completedSectors.scaling L
    ∃ u : completedHilbert.E, finiteCount (base c) m u ∧ boundedEnergy (base c) (R/L) u ∧
      ‖u‖ ≤ ‖z‖ ∧ ‖V v - u‖ ≤ L^(-3/4 : ℝ) * ‖z‖ := by
  intro R m V
  let E := completedSectors.jointEnergy c.hbar 1
  let v₀ := E.P (Iic R) v
  have hLp := zero_lt_one.trans_le hL
  have hR : 0 < R := Real.rpow_pos_of_pos hLp _
  have hWave (n : ℕ) : ∀ᵐ k ∂volume,
      R < (freeTotal c.hbar k).1 + n → (base c).F.wave n v₀ k = 0 := by
    filter_upwards [(shellEnergy c.hbar 1).spectral_event completedSectors (Iic R)
      measurableSet_Iic n v] with k hk hHigh
    rw [shellEnergy_value, mul_one, mem_Iic, ite_eq_right (not_le_of_gt hHigh)] at hk
    exact hk
  have hCount : finiteCount (base c) m v₀ := by
    apply (finiteCount_iff _ _).mpr
    intro n hn
    have hBig : R < n := (Nat.le_ceil R).trans_lt (Nat.cast_lt.mpr hn)
    filter_upwards [hWave n] with k hk
    have hNonneg : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun _ _ => by positivity [c.quantum]
    exact hk (hBig.trans_le (le_add_of_nonneg_left hNonneg))
  have hEnergy : boundedEnergy (base c) R v₀ := by
    apply (boundedEnergy_iff _ _).mpr
    intro n
    filter_upwards [hWave n] with k hk hBig
    exact hk (hBig.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  refine ⟨V v₀, ?_, ?_, ?_, ?_⟩
  · exact (QG.Scalar.Integration.fock_number_scaling (base c).F hLp (measurableSet_Iic (a := (m : ℝ))) v₀).trans
      (congrArg V hCount)
  · have hCap := rareReturn_reached_comoving_cap (x := base c) completedSectors rfl
      hLp R (V v₀)
    change V ((base c).F.energy.P (Iic R) (V.symm (V v₀))) = _ at hCap
    rw [V.symm_apply_apply, show (base c).F.energy.P (Iic R) v₀ = v₀ from hEnergy] at hCap
    exact hCap.symm
  · rw [V.norm_map]
    obtain ⟨y, hy, hyN⟩ := powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
      (by norm_num : (0 : ℝ) ≤ 24) hz
    rw [← (powerZero E v y).mp hy] at hyN
    exact (response_projection_contract (x := base c) E measurableSet_Iic v).trans hyN
  · have hSplit : v - v₀ = E.P (Ioi R) v := sub_eq_iff_eq_add'.mpr
      (rareReturn_spectral_compl E R v).symm
    obtain ⟨y, hy, hyN⟩ := relativeEntry_incident_tail E hR.le
      (by norm_num : (0 : ℝ) ≤ 24) hz
    rw [← map_sub, V.norm_map, hSplit, (powerZero E _ _).mp hy]
    refine hyN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))
    calc
      _ ≤ R^(0-24 : ℝ) := Real.rpow_le_rpow_of_nonpos hR
        (le_add_of_nonneg_left zero_le_one) (by norm_num)
      _ = _ := by
        dsimp only [R]
        rw [← Real.rpow_mul hLp.le]
        norm_num

end QG.Scalar.Dynamics.Einstein
