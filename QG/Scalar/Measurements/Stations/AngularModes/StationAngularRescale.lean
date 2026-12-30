import QG.Scalar.Measurements.Stations.AngularModes.StationAngularSymbol
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularGap
import QG.ScalarModel.Packets

/-! Compact rescaled parameters and a uniform gap outside the degree annulus. -/

open QG.ScalarModel Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Dividing by the resolution plus the angular degree gives compact phase and
eigenvalue parameters, with a uniform separation off the annulus. -/
theorem stationAngularRescale {K : Set Space3} (hs : ∀ x ∈ K, x 0 ≠ 0)
    {B a v d D : ℝ} (ha : 0 < a) (hv : 0 < v) (hd : 0 < d) (hD : 0 < D)
    (hlo : 2*d^2 < v^2) (hhi : B*a^2 < D^2)
    (hB : ∀ l u : ℝ, |l| ≤ a → |u| ≤ a → ∀ x ∈ K,
      stationAngularSymbol (stationAngularSlope l u) x ≤ B*a^2) :
    ∃ δ > (0 : ℝ), ∀ {N l u : ℝ}, 1 ≤ N → |l/N| ≤ a → |u/N| ≤ a → v ≤ u/N →
      ∀ j : ℕ, (j : ℝ) < d*N ∨ D*N < (j : ℝ) →
      let R := N+j
      (l/R, u/R, (j : ℝ)*(j+1)/R^2) ∈
        Icc (-a) a ×ˢ Icc (-a) a ×ˢ Icc (0 : ℝ) 2 ∧
      ∀ n : Angle, n.val ∈ K → δ ≤
        |stationAngularSymbol (stationAngularSlope (l/R) (u/R)) n.val - (j : ℝ)*(j+1)/R^2| := by
  obtain ⟨δ, hδ, hGap⟩ := stationAngularGap hd hD hlo hhi
  refine ⟨δ, hδ, ?_⟩
  intro N l u hN hl hu hvu j hj R
  have hNPos : 0 < N := zero_lt_one.trans_le hN
  have hNR : N ≤ R := le_add_of_nonneg_right (Nat.cast_nonneg j)
  have hR : 0 < R := hNPos.trans_le hNR
  have hRange (t : ℝ) (ht : |t/N| ≤ a) : t/R ∈ Icc (-a) a := by
    apply abs_le.mp
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    have ht' : |t| ≤ a*N := (div_le_iff₀ hNPos).mp
      (by simpa only [abs_div, abs_of_pos hNPos] using ht)
    exact ht'.trans (mul_le_mul_of_nonneg_left hNR ha.le)
  have hEigen : (j : ℝ)*(j+1)/R^2 ∈ Icc (0 : ℝ) 2 := by
    refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos hR)).mpr ?_⟩
    have hjR : (j : ℝ) ≤ R := le_add_of_nonneg_left hNPos.le
    have hjOneR : (j : ℝ) + 1 ≤ R := by simpa only [R, add_comm] using add_le_add_right hN (j : ℝ)
    calc
      _ ≤ R * R := mul_le_mul hjR hjOneR (by positivity) hR.le
      _ ≤ 2 * R^2 := by nlinarith only [sq_nonneg R]
  refine ⟨⟨hRange l hl, hRange u hu, hEigen⟩, ?_⟩
  intro n hn
  have hLower : v^2 ≤ stationAngularSymbol (stationAngularSlope (l/N) (u/N)) n.val :=
    (pow_le_pow_left₀ hv.le hvu 2).trans
      (stationAngularSymbol_lower (l/N) (u/N) (mem_sphere_zero_iff_norm.mp n.property) (hs n.val hn))
  have hMultiply (t : ℝ) : (N/R) * (t/N) = t/R := by
    field_simp [hNPos.ne', hR.ne']
  have hScale := stationAngularSymbol_scale (l/N) (u/N) (N/R) n.val
  rw [hMultiply l, hMultiply u] at hScale
  rw [hScale]
  exact hGap hNPos hLower (hB (l/N) (u/N) hl hu n.val hn) j hj

end QG.Scalar.Measurements.Stations
