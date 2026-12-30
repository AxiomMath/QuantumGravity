import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourCut
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourDyadicCount
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoadEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! The joint cut of the scaled, displaced Newton colour input. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- Cut the number at the rounded fourth power of the scale, then cut the
energy to the incident band. -/
def newtonColourInput (c : Constants) (L : ℝ) (f : Amp)
    (v : completedHilbert.E) : completedHilbert.E :=
  let e := L * normAmp (toEnergy c f)^2
  let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
  let E : Spectrum completedHilbert := (base c).F.energy
  let N : Spectrum completedHilbert := (base c).F.number
  E.P (newtonColourBand e 1) (N.P (Iic (⌈L^4⌉₊ : ℝ)) u)

/-- At sufficiently large scale the joint cut preserves the prescribed energy
and number support, with an inverse-eighth error and a norm bounded by the
incident norm. The number tail estimate holds for every doubling at the same
scale threshold. -/
theorem newton_colour_input {c : Constants} {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → b ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
      let e := L * normAmp (toEnergy c f)^2
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      let E : Spectrum completedHilbert := (base c).F.energy
      let N : Spectrum completedHilbert := (base c).F.number
      let w := newtonColourInput c L f v
      E.P (newtonColourBand e 1) w = w ∧
        finiteCount (base c) ⌈L^4⌉₊ w ∧ ‖w‖ ≤ ‖v‖ ∧ ‖u - w‖ ≤ 2 * (L^8)⁻¹ ∧
        ∀ k : ℕ,
          ‖u - N.P (Iic ((2^k * ⌈L^4⌉₊ : ℕ) : ℝ)) u‖ ≤
            2 * (L^8)⁻¹ * (1/4 : ℝ)^k := by
  filter_upwards [newton_colour_load_energy (c := c) completedSectors hb,
    newton_colour_dyadic_count c] with L hEnergy hCount
  intro f hf hfWeights hfEnergy hLower hNorm v hv e u E N w
  have hFree := NewtonWeight.joint.free (c := c) (S := completedSectors)
    (by norm_num : 0 ≤ (16 : ℝ)) hv
  have hE : ‖u - E.P (Icc (e - e/1000) (e + e/1000)) u‖ ≤ (L^8)⁻¹ :=
    hEnergy hf hfWeights hfEnergy hLower hNorm hFree
  have hDyadic := hCount hf hfWeights hNorm hv
  have hN : ‖u - N.P (Iic (⌈L^4⌉₊ : ℝ)) u‖ ≤ (L^8)⁻¹ := by
    simpa only [pow_zero, one_mul, mul_one] using hDyadic 0
  obtain ⟨_, hwCount, hwEnergy, hwNorm, hwError⟩ :=
    newton_colour_cut c (e - e/1000) (e + e/1000) ⌈L^4⌉₊ u
  have huNorm : ‖u‖ = ‖v‖ := by simp only [u, LinearIsometryEquiv.norm_map]
  simp only [w, newtonColourInput, newtonColourBand, one_mul]
  refine ⟨hwEnergy, hwCount, hwNorm.trans_eq huNorm, hwError.trans ?_, ?_⟩
  · rw [two_mul]
    exact add_le_add hE hN
  · intro k
    refine (hDyadic k).trans ?_
    rw [two_mul, add_mul]
    exact le_add_of_nonneg_left (mul_nonneg ((norm_nonneg _).trans hN) (by positivity))

end QG.Scalar.Laboratory
