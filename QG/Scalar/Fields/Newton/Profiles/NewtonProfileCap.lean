import QG.Scalar.Fields.Newton.Profiles.NewtonProfileMask
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoadEnergy

/-! Removal of the free-energy cap and carrier on the physical Newton colour profile. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- On the scaled, displaced graph ball with fixed positive lower and upper
squared energy bounds, the two ordered physical charge factors approximate
the global colour mask to within `4 * (L^8)⁻¹` in Hilbert norm. The estimate
holds uniformly near the compact set of centres and for all dyads satisfying
the lower bound on the cap radius. -/
theorem newton_profile_cap {N : ℕ} {c : Constants}
    (w : SplittingWindows N c) (W : Windows) (Ec δ a : ℝ)
    {B : ℕ → ℕ → Op completedHilbert} (hB : NewtonColourProfiles w W Ec δ a B)
    (hMask : ∀ j i, NewtonColourMask c (B j i))
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P))
    {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        (b ≤ normAmp (toEnergy c f)^2 ∧ normAmp (toEnergy c f)^2 ≤ A) →
        Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ {v z : completedHilbert.E},
          Graph ((completedSectors.fock c.hbar).energy.power 16) v z →
          ‖z‖ ≤ L^(1/4 : ℝ) →
          ∀ j i : ℕ, L^(3/5 : ℝ) ≤ r (w.d + i) →
            let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
            let s := r (w.d + i)
            let t := (w.J i : ℝ)
            let X := ((newtonColourCharge c (r j) (1/s)).spectral completedSectors).bounded
              (fun q => (newtonColourLogFactor δ a t q : ℂ))
            let Y := ((newtonColourCharge c (r j) (t^32/s)).spectral completedSectors).bounded
              (fun q => (newtonColourAffineFactor δ t q : ℂ))
            ‖B j i u - X (Y u)‖ ≤ 4 * (L^8)⁻¹ := by
  obtain ⟨ρ, hρ, hMaskApprox⟩ := newton_profile_mask w W Ec δ a hB hMask hP hCompact
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).eventually_ge_atTop
    (2 * A / c.mass)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hMaskApprox, QG.Scalar.Laboratory.newton_colour_load_energy (c := c)
    completedSectors hb, eventually_ge_atTop (1 : ℝ), hGrow] with L hMaskApprox hLoad hL hGrow
  intro p hp f hfE hClose hEnergy hf hfW hWeight v z hz hzNorm j i hs u s t X Y
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let d := L * normAmp (toEnergy c f)^2
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := Icc (d - d/1000) (d + d/1000)
  let J := Iic (c.mass * s^2)
  let T := E.P I
  let Q := E.P J
  have hWindow : ‖u - T u‖ ≤ (L^8)⁻¹ :=
    hLoad hf hfW hfE hEnergy.1 hWeight ⟨z, hz, hzNorm⟩
  have hPower : L * L^(1/5 : ℝ) = (L^(3/5 : ℝ))^2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hLpos.le,
      show (3/5 : ℝ) * 2 = 1 + 1/5 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
  have hUpper : d + d/1000 ≤ c.mass * s^2 := calc
    d + d/1000 ≤ L * (A + A/1000) := by
      dsimp only [d]
      linarith only [mul_le_mul_of_nonneg_left hEnergy.2 hLpos.le]
    _ ≤ L * (2 * A) :=
      mul_le_mul_of_nonneg_left (by linarith only [hA]) hLpos.le
    _ ≤ L * (c.mass * L^(1/5 : ℝ)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀' hMass).mp hGrow) hLpos.le
    _ = c.mass * (L^(3/5 : ℝ))^2 := by rw [mul_left_comm, hPower]
    _ ≤ c.mass * s^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hs 2) hMass.le
  have hSubset : I ⊆ J := fun _ hx => hx.2.trans hUpper
  have hFixed : Q (T u) = T u := by
    change (E.P J * E.P I) u = E.P I u
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc, inter_eq_right.mpr hSubset]
  have hCap : ‖u - Q u‖ ≤ 2 * (L^8)⁻¹ := by
    have hDiff : u - Q u = (u - T u) - Q (u - T u) := by
      rw [map_sub, hFixed]
      abel
    have hQnorm : ‖Q (u - T u)‖ ≤ ‖u - T u‖ :=
      (fromSpectral E).contract measurableSet_Iic _
    rw [hDiff, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hWindow (hQnorm.trans hWindow))
  have hCarrier : (L^10)⁻¹ * ‖z‖ ≤ (L^8)⁻¹ := calc
    _ ≤ (L^10)⁻¹ * L^2 := by
      refine mul_le_mul_of_nonneg_left (hzNorm.trans ?_) (by positivity)
      rw [← Real.rpow_natCast L 2]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = (L^8)⁻¹ := by field_simp
  calc
    ‖B j i u - X (Y u)‖ ≤ 2 * (L^10)⁻¹ * ‖z‖ + ‖u - Q u‖ :=
      hMaskApprox p hp hfE hClose hf hfW hWeight hz j i
    _ ≤ 4 * (L^8)⁻¹ := by
      linarith only [hCarrier, hCap]

end QG.Scalar.Fields
