import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLadder

/-! The incident scaling, compatible dyads and the count cutoff for the
two signed partial rotations. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private ray_weight_le ray_count_budget from QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests
open private colour_count_error_mono from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- For every comparable dyad, the incident count cutoff fits inside
the dyadic ceiling with one count to spare. -/
theorem newton_hit_scale (c : Constants) {b B : ℝ} (hb : 0 < b) (hB : 0 < B) (j₀ : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b*L ≤ d → d ≤ B*L → ∀ j,
      d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      j₀ ≤ j ∧ b/(8*c.mass)*L ≤ r j ∧ r j ≤ (8*B/c.mass)*L ∧
        16 ≤ ⌈L^4⌉₊ ∧ ⌈L^4⌉₊+1 ≤ ⌊(r j)^5⌋₊ ∧ ((r j)^10)⁻¹ ≤ (L^8)⁻¹ := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  let a := b / (8*c.mass)
  have ha : 0 < a := div_pos hb (mul_pos (by norm_num) hMass)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_gt_atTop (r j₀ / a),
    eventually_ge_atTop (3 / a^5)] with L hTwo hLate hLarge
  intro d hdLo hdHi j hMeet
  have hOne : 1 ≤ L := le_trans (by norm_num) hTwo
  have hL : 0 < L := zero_lt_one.trans_le hOne
  have hrLo : a*L ≤ r j := calc
    _ = (b*L) / (8*c.mass) := by dsimp only [a]; ring
    _ ≤ r j := (div_le_iff₀ (mul_pos (by norm_num) hMass)).mpr
      (by linarith only [hdLo, hMeet.1])
  have hEightB : 0 < 8*B := mul_pos (by norm_num) hB
  have hrHi : r j ≤ (8*B/c.mass)*L := calc
    _ = (8*B/c.mass) * (c.mass*r j/(8*B)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hEightB).mpr (by linarith only [hdHi, hMeet.2]))
      (div_nonneg hEightB.le hMass.le)
  have hj : j₀ ≤ j := by
    by_contra! hTooEarly
    have hDyad : r j ≤ r j₀ := pow_le_pow_right₀ (by norm_num) hTooEarly.le
    exact ((div_lt_iff₀ ha).mp hLate).not_ge (by linarith only [hrLo, hDyad])
  have hSixteen : 16 ≤ ⌈L^4⌉₊ := by
    have h16 : (16:ℝ) ≤ L^4 := by
      simpa only [show (2:ℝ)^4 = 16 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hTwo 4
    exact_mod_cast (h16.trans (Nat.le_ceil (L^4)))
  have hL4 : 1 ≤ L^4 := one_le_pow₀ hOne
  have hPower : 3 * L^4 ≤ (r j)^5 := calc
    _ ≤ (L * a^5) * L^4 := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (pow_pos ha 5)).mp hLarge) (pow_nonneg hL.le _)
    _ = (a*L)^5 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg ha.le hL.le) hrLo 5
  have hFloor : ⌈L^4⌉₊ + 1 ≤ ⌊(r j)^5⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_one]
    exact (show (⌈L^4⌉₊ : ℝ) + 1 ≤ 3*L^4 from
      by linarith only [hL4, Nat.ceil_lt_add_one (pow_nonneg hL.le 4)]).trans hPower
  have hInverse : ((r j)^10)⁻¹ ≤ (L^8)⁻¹ := by
    apply inv_anti₀ (pow_pos hL 8)
    have hFourth : L^4 ≤ (r j)^5 := le_trans (by linarith only [hL4]) hPower
    calc
      _ = (L^4)^2 := by ring
      _ ≤ ((r j)^5)^2 := pow_le_pow_left₀ (pow_nonneg hL.le 4) hFourth 2
      _ = _ := by ring
  exact ⟨hj, hrLo, hrHi, hSixteen, hFloor, hInverse⟩

/-- The common incident count cutoff controls the tail along either
partial rotation, including after the signed first factor. -/
theorem newton_hit_count {c : Constants} (D : Bool → NewtonLocalGroup c)
    {A R : ℝ} (hA : 0 < A) (hR : 1 ≤ R) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ R * L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      ∀ {v : completedHilbert.E}, ‖v‖ ≤ 1 →
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      ∀ i : Bool, ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
        let y := (D i).flow t (if i then (D false).flow (-1/c.hbar) u else u)
        ‖y - newtonHitQ ⌈L^4⌉₊ y‖ ≤ 3*(L^8)⁻¹ := by
  obtain ⟨K, hK, hFlight⟩ := newton_ray_count_pair D hA
  filter_upwards [hFlight, newton_ray_initial_count_scaled (c := c) completedSectors hR,
    ray_count_budget zero_lt_one hK] with L flight start budget
  intro f hf hw h65 hMean v hv hGraph u i t ht y
  have hStart := start hf hw (ray_weight_le hf hw h65 (by decide)) hMean hGraph
  have hNorm : ‖u‖ ≤ 1 := by simpa only [u, LinearIsometryEquiv.norm_map] using hv
  have hBudget : ⌈K*L^2⌉₊ ≤ ⌈L^4⌉₊ := (budget (d := L) (by rw [one_mul])).1
  have hTail := flight u hNorm hStart i ht
  exact (colour_count_error_mono (base c).F.number (Nat.cast_le.mpr hBudget) y).trans hTail

end QG.Scalar.Laboratory
