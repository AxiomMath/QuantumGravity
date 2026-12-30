import QG.Scalar.Laboratory.Newton.Flow.NewtonOrbit
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuScaling
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuRate

/-! Dilation of the full incident list to one laboratory ceiling.
The germ uses the activation and both ordered copies of every row. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private orbit_menu_dilated_point from QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuRate

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private abbrev E := ↥freeSpace

/-- The radius for rescaling a list is independent of its indices
and of the two laboratory scales. -/
theorem orbit_menu_germ (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ ρ > (0:ℝ), ∀ {x : Realized c} {M : UpperMesh} (d : Design c M)
      {m : ℕ} {A : CellRegion.Data x d.windows a m}
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages A (fun j => b j) ℓ C₀)
      {L N : ℝ} (hL : 0 < L) (hN : 0 < N), N/2 ≤ L → L ≤ N →
    ∀ {B : Finset ℕ} {f g : ℕ → E → ℝ},
      (∀ i ∈ B, ∃ hi : m ≤ i, OrbitRowReading d P hL hi (f i) ∧
        OrbitRowReading d P hN hi (g i)) →
    ∀ {y : Amp}, X 6 y → xNorm 6 y ≤ ρ/128 →
      (fun p => ∑ i ∈ B, f i p) =ᶠ[𝓝 (newtonPoint y)]
        (fun p => (L/N)⁻¹ * ∑ i ∈ B, g i (newtonPhaseDilation (div_pos hL hN) p)) := by
  obtain ⟨ρ,hρ,scale⟩ := orbit_menu_scaling c ha
  refine ⟨ρ,hρ,?_⟩
  intro x M d m A b ℓ C₀ P L N hL hN hHalf hTop B f g hRows y hy hSize
  have hTwo := lower_X (by decide : 2 ≤ 6) hy
  have hBound := hTwo.2.trans hSize
  have hSmall : ‖newtonPoint y‖ < ρ :=
    ((newton_point_norm_le hTwo.1).trans hBound).trans_lt (by linarith only [hρ])
  have ha₀ := div_pos hL hN
  have hRoot : Real.sqrt (L/N) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ((div_le_one hN).mpr hTop)
  have hInv : max 1 (L/N)⁻¹ ≤ 2 := by
    rw [inv_div]
    exact max_le (by norm_num) ((div_le_iff₀ hL).mpr (by linarith only [hHalf]))
  have hDilate : ‖newtonPhaseDilation ha₀ (newtonPoint y)‖ < ρ := by
    rw [orbit_menu_dilated_point ha₀ hTwo.1]
    obtain ⟨hd,hBound'⟩ := dilatedEnergy_X_of_pos ha₀ hTwo.1
    refine ((newton_point_norm_le hd).trans hBound').trans_lt ?_
    calc
      _ ≤ Real.sqrt (L/N) * (max 1 (L/N)⁻¹)^2 * (ρ/128) :=
        mul_le_mul_of_nonneg_left hBound (by positivity)
      _ ≤ (1 * (2:ℝ)^2) * (ρ/128) := mul_le_mul_of_nonneg_right
        (mul_le_mul hRoot (pow_le_pow_left₀ (by positivity) hInv 2)
          (by positivity) zero_le_one) (by positivity)
      _ < ρ := by linarith only [hρ]
  have hRow (i : ℕ) (hi : i ∈ B) : f i =ᶠ[𝓝 (newtonPoint y)]
      fun p => (L/N)⁻¹ * g i (newtonPhaseDilation ha₀ p) := by
    obtain ⟨hj,hf,hg⟩ := hRows i hi
    exact scale d P hL hN hj hf hg _ hSmall hDilate
  filter_upwards [(eventually_all_finset B).mpr hRow] with p hp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl hp

end QG.Scalar.Dynamics.Einstein
