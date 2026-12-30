import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftLegCut
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftWindows

/-! The inverse conversion on the actual scaled and displaced column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesBlocks
open Scattering.RadialRegistration (base)

set_option autoImplicit false

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}

/-- The total-energy projection of a soft-leg approximation is fixed by the
inverse conversion. Its distance to the original column bounds the conversion error. -/
theorem newton_soft_conversion {V : Unitary completedHilbert completedHilbert}
    (installed : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hL : NewtonSoftPosition c first L) (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      normAmp (toEnergy c f) ^ 2 ≤ C →
      normAmp (weightAmp (labelWeight 17) f) ≤ T ^ (1 / 4 : ℝ) →
      ∀ {v z : completedHilbert.E},
        Graph ((completedSectors.fock c.hbar).energy.power 16) v z →
        let u := completedSectors.scaling T (completedSectors.displacement (T • f) v)
        ‖V.symm u - u‖ ≤ 4 * (T ^ 5)⁻¹ * ‖z‖ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), newton_soft_energy (c := c) completedSectors C,
    newton_soft_leg_cut (c := c) completedSectors] with T hT hEnergy hLeg
  intro f hf hfW hfE hC h17 v z hz u
  let E : Spectrum completedHilbert := (base c).F.energy
  let A := Iic (c.mass * T ^ 2 / 4)
  let P := E.P A
  have hA : MeasurableSet A := measurableSet_Iic
  have hTail : ‖u - P u‖ ≤ (T ^ 10)⁻¹ * ‖z‖ :=
    hEnergy hf hfW hfE hC h17 hz
  obtain ⟨y, hy, hSoft⟩ := hLeg hf hfW h17 hz
  have hBounded : boundedEnergy (base c) (c.mass * T ^ 2 / 4) (P y) := by
    change P (P y) = P y
    have h := E.inter A A hA hA
    rw [inter_self] at h
    exact (DFunLike.congr_fun h y).symm
  have hFix : V.symm (P y) = P y :=
    (newton_soft_windows installed hB hL (hSoft.project hA) hBounded).2
  have hContract : ‖P u - P y‖ ≤ ‖u - y‖ := by
    rw [← map_sub]
    exact (fromSpectral E).toEvents.contract hA _
  have hInv : (T ^ 10)⁻¹ ≤ (T ^ 5)⁻¹ :=
    inv_anti₀ (pow_pos (zero_lt_one.trans_le hT) 5) (pow_le_pow_right₀ hT (by decide))
  have hClose : ‖u - P y‖ ≤ 2 * (T ^ 5)⁻¹ * ‖z‖ := calc
    ‖u - P y‖ = ‖(u - P u) + (P u - P y)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u - P u‖ + ‖P u - P y‖ := norm_add_le _ _
    _ ≤ (T ^ 5)⁻¹ * ‖z‖ + (T ^ 5)⁻¹ * ‖z‖ :=
      add_le_add (hTail.trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _)))
        (hContract.trans hy)
    _ = _ := by ring
  calc
    ‖V.symm u - u‖ = ‖(V.symm u - V.symm (P y)) + (P y - u)‖ := by
      rw [hFix, sub_add_sub_cancel]
    _ ≤ ‖V.symm u - V.symm (P y)‖ + ‖P y - u‖ := norm_add_le _ _
    _ = ‖u - P y‖ + ‖u - P y‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev (P y) u]
    _ ≤ 4 * (T ^ 5)⁻¹ * ‖z‖ := by linarith only [hClose]

end QG.Scalar.Laboratory
