import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoadEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoadCount
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourCut
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! Simultaneous energy and number localization of the Newton colour load. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

private theorem colour_count_error_mono {H : Hilbert} (N : Spectrum H) {r s : ℝ}
    (hrs : r ≤ s) (u : H.E) : ‖u - N.P (Iic s) u‖ ≤ ‖u - N.P (Iic r) u‖ := by
  have hRest (t : ℝ) : u - N.P (Iic t) u = N.P (Ioi t) u := by
    rw [← compl_Iic, sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl N measurableSet_Iic u).symm
  have hProd : N.P (Ioi s) = N.P (Ioi s) * N.P (Ioi r) := by
    rw [← N.inter _ _ measurableSet_Ioi measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hrs)]
  rw [hRest s, hRest r]
  calc
    ‖N.P (Ioi s) u‖ = ‖N.P (Ioi s) (N.P (Ioi r) u)‖ :=
      congrArg (fun P : Op H => ‖P u‖) hProd
    _ ≤ ‖N.P (Ioi r) u‖ := (fromSpectral N).toEvents.contract measurableSet_Ioi _

set_option maxHeartbeats 1600000 in
/-- The displaced and scaled input admits a joint cut with inverse-eighth
error and norm bounded by the incident norm. -/
theorem newton_colour_load {c : Constants} {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → b ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
      let d := L * normAmp (toEnergy c f)^2
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      ∃ w : completedHilbert.E,
        (base c).F.energy.P (Icc (d - d/1000) (d + d/1000)) w = w ∧
          finiteCount (base c) ⌈d^4⌉₊ w ∧ ‖w‖ ≤ ‖v‖ ∧ ‖u - w‖ ≤ 2 * (L^8)⁻¹ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    newton_colour_load_energy (c := c) completedSectors hb,
    newton_colour_load_count (c := c) completedSectors hb] with L hL hEnergy hCount
  intro f hf hfWeights hfEnergy hLower hNorm v hv d u
  have hFree := NewtonWeight.joint.free (c := c) (S := completedSectors)
    (by norm_num : 0 ≤ (16 : ℝ)) hv
  have hLabel : normAmp (weightAmp (labelWeight 10) f) ≤ L^(1/4 : ℝ) := by
    have hWeight := (weightAmp_budget hf (LabelBounds.measurable_labelWeight 10)
      (hfWeights 17) zero_le_one fun k => by
        rw [abs_of_nonneg (labelWeight_nonneg 10 k), abs_of_nonneg (labelWeight_nonneg 17 k),
          one_mul]
        exact labelWeight_mono (by decide : 10 ≤ 17) k).2
    exact (by simpa only [one_mul] using hWeight : _ ≤ _).trans hNorm
  have hSmall : (completedSectors.jointEnergy c.hbar 1).graphBound 8 v (L^(1/4 : ℝ)) := by
    obtain ⟨y, hy, hY⟩ := hv
    obtain ⟨z, hz, hZ⟩ := powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
      (by norm_num : (8 : ℝ) ≤ 16) hy
    exact ⟨z, hz, hZ.trans hY⟩
  have hd : b * L ≤ d := by
    dsimp only [d]
    rw [mul_comm b L]
    exact mul_le_mul_of_nonneg_left hLower (zero_le_one.trans hL)
  let E : Spectrum completedHilbert := (base c).F.energy
  let N : Spectrum completedHilbert := (base c).F.number
  let a := d - d/1000
  let A := d + d/1000
  let n := ⌈d^4⌉₊
  let w := E.P (Icc a A) (N.P (Iic (n : ℝ)) u)
  have hE : ‖u - E.P (Icc a A) u‖ ≤ (L^8)⁻¹ :=
    hEnergy hf hfWeights hfEnergy hLower hNorm hFree
  have hN : ‖u - N.P (Iic (d^4)) u‖ ≤ (L^8)⁻¹ :=
    hCount hd hf (hfWeights 10) hLabel hSmall
  have hRounded := (colour_count_error_mono N (Nat.le_ceil (d^4)) u).trans hN
  obtain ⟨_, hwCount, hwEnergy, hwNorm, hwError⟩ := newton_colour_cut c a A n u
  have huNorm : ‖u‖ = ‖v‖ := by simp only [u, LinearIsometryEquiv.norm_map]
  refine ⟨w, hwEnergy, hwCount, hwNorm.trans_eq huNorm, hwError.trans ?_⟩
  rw [two_mul]
  exact add_le_add hE hRounded

end QG.Scalar.Laboratory
