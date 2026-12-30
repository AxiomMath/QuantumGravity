import QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalDomain

/-! Transfer of the position estimate to the finite-count generator output. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- A contractive position test on the scaled graph approximation controls the
finite-count generator output on any nearby incident vector. -/
theorem opening_output_position {c : Constants} :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → L^(-1/100 : ℝ) ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let U := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
      ∀ (G : Spectrum completedHilbert) (F : ℕ → Op completedHilbert),
        (∀ k (p : completedHilbert.E), finiteCount (base c) k p →
          Graph G.operator p (F k p) ∧ ‖F k p‖ ≤ 1 * ((k : ℝ) + 1) * ‖p‖) →
      let n := ⌈L^4⌉₊
      ∀ {x y z : completedHilbert.E}, finiteCount (base c) n x →
        ‖x - U v‖ ≤ 4 * (L^8)⁻¹ →
        Graph G.operator (U v) (U y) →
        ‖(L : ℂ)⁻¹^2 • y - z‖ ≤ 2 * (L^8)⁻¹ →
      ∀ (R : Op completedHilbert), (∀ p, ‖R p‖ ≤ ‖p‖) →
        ‖R (U z) - U z‖ ≤ 3 * (L^7)⁻¹ →
        ‖R (F n x) - F n x‖ ≤ L⁻¹ / 4 := by
  filter_upwards [opening_colour_input (c := c), eventually_ge_atTop (4000 : ℝ)]
    with L hCut hLarge
  intro f hf hWeights hEnergy hLower h₁₇ U v hv G F hStep n x y z hx hNear hy hScaled R hR hPos
  have hL : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 4000).trans hLarge
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨_, _, _, _, hTail⟩ := hCut hf hWeights hEnergy hLower h₁₇ hv
  have hDomain (k : ℕ) (p : completedHilbert.E) (hp : finiteCount (base c) k p) :
      ∃ a, Graph G.operator p a ∧ ‖a‖ ≤ 1 * ((k : ℝ) + 1) * ‖p‖ :=
    ⟨F k p, hStep k p hp⟩
  have hNear' : ‖U v - x‖ ≤ 4 * (L^8)⁻¹ := by
    rw [norm_sub_rev]
    exact hNear
  have hTailPrice : 2 * (L^8)⁻¹ ≤ 4 * (L^8)⁻¹ :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨a, ha, hRecover⟩ := newton_local_domain c G zero_le_one hDomain
    (by positivity) (U v) x hx hNear'
    (fun k => (hTail k).trans (mul_le_mul_of_nonneg_right hTailPrice (by positivity)))
  have hGraphError : ‖F n x - U y‖ ≤ 480 * (L^4)⁻¹ := calc
    _ ≤ 40 * 1 * ((n : ℝ) + 1) * (4 * (L^8)⁻¹) := by
      rw [norm_sub_rev, ← graphUnique ha hy]
      exact hRecover (F n x) (hStep n x hx).1
    _ ≤ 40 * 1 * (3 * L^4) * (4 * (L^8)⁻¹) := by
      gcongr
      exact ceil_price (one_le_pow₀ hL)
    _ = _ := by field_simp; ring
  let q := (L : ℂ)^2
  let w := q • U z
  have hq : ‖q‖ = L^2 := by
    dsimp only [q]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hL₀.le]
  have hCancel : q * (L : ℂ)⁻¹^2 = 1 := by
    dsimp only [q]
    rw [← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL₀.ne'), one_pow]
  have hApprox : ‖U y - w‖ ≤ 2 * (L^6)⁻¹ := calc
    _ = ‖q • U ((L : ℂ)⁻¹^2 • y - z)‖ := by
      change ‖U y - q • U z‖ = _
      rw [map_sub, map_smul, smul_sub, smul_smul, hCancel, one_smul]
    _ ≤ L^2 * (2 * (L^8)⁻¹) := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, hq]
      exact mul_le_mul_of_nonneg_left hScaled (by positivity)
    _ = _ := by field_simp
  have hPosition : ‖R w - w‖ ≤ 3 * (L^5)⁻¹ := calc
    _ = ‖q • (R (U z) - U z)‖ := by
      change ‖R (q • U z) - q • U z‖ = _
      rw [map_smul, smul_sub]
    _ ≤ L^2 * (3 * (L^7)⁻¹) := by
      rw [norm_smul, hq]
      exact mul_le_mul_of_nonneg_left hPos (by positivity)
    _ = _ := by field_simp
  have hDistance : ‖F n x - w‖ ≤ 480 * (L^4)⁻¹ + 2 * (L^6)⁻¹ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (U y) _).trans (add_le_add hGraphError hApprox)
  have hContract : ‖R (F n x) - R w‖ ≤ ‖F n x - w‖ := by
    rw [← map_sub]
    exact hR _
  have hDecay (k : ℕ) (hk : 2 ≤ k) : (L^k)⁻¹ ≤ (L^2)⁻¹ :=
    inv_anti₀ (pow_pos hL₀ 2) (pow_le_pow_right₀ hL hk)
  calc
    _ ≤ ‖R (F n x) - R w‖ + (‖R w - w‖ + ‖w - F n x‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (R w) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ w _))
    _ ≤ 2 * (480 * (L^4)⁻¹ + 2 * (L^6)⁻¹) + 3 * (L^5)⁻¹ := by
      rw [norm_sub_rev w (F n x)]
      linarith only [hContract, hDistance, hPosition]
    _ ≤ 967 * (L^2)⁻¹ := by
      linarith only [hDecay 4 (by decide), hDecay 6 (by decide), hDecay 5 (by decide)]
    _ ≤ (L / 4) * (L^2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [hLarge]) (by positivity)
    _ = _ := by field_simp

end QG.Scalar.Dynamics.Einstein
