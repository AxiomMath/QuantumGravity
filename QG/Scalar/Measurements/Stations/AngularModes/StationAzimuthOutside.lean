import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthDecay
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularWindow
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthRate

/-! Uniform rapid decay of individual azimuthal coefficients outside the signed window. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private rotationDeriv from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private stationBandCount_sq_le from QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthRate

set_option autoImplicit false

theorem stationAzimuth_outside {A : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    (r : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {N : ℕ}, 2 ≤ N → ∀ (k : Scale N) (i : Fin k.s) (l u μ m : ℝ),
      v*N ≤ μ → 0 ≤ m → |μ/N - stationBandCentre u D i| ≤ D/(4*k.s) →
      m/N ∉ stationBandWindow u D i → ∀ (Y : Function3), ContDiff ℝ 2 Y →
      (∀ x, rotationDeriv 0 1 (rotationDeriv 0 1 Y) x = -(m^2) * Y x) →
      (∫ n : Angle, (Y n.val)^2 ∂solid) = 1 →
      (N:ℝ)^r * |∫ n : Angle, (A n.val * stationAngularOsc l μ 0 n.val) * Y n.val ∂solid| ≤ C := by
  obtain ⟨M,hM,hDecay⟩ := stationAzimuth_decay hA hs (2*r)
  let L := (1 + v⁻¹) * (8/D)
  let K := L^2 * 8
  have hV : 0 ≤ 1 + v⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hv.le)
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (by norm_num)
  refine ⟨M * K^r, mul_nonneg hM (pow_nonneg hK _), ?_⟩
  intro N hN k i l u μ m hμN hm hCarrier hOutside Y hY hEig hNorm
  have hNOne : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNPos : (0:ℝ) < N := zero_lt_one.trans_le hNOne
  have hSPos : (0:ℝ) < k.s := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hvμ : v ≤ μ := (le_mul_of_one_le_right hv.le hNOne).trans hμN
  have hμ : 0 < μ := hv.trans_le hvμ
  let δ := D/(8*(k.s:ℝ)) * (N:ℝ)
  have hδ : 0 < δ := mul_pos (div_pos hD (mul_pos (by norm_num) hSPos)) hNPos
  have hSub := (stationBandWindow_gap hD i (div_nonneg hμ.le hNPos.le) hCarrier hOutside).1
  rw [← sub_div, abs_div, abs_of_pos hNPos] at hSub
  have hGap : δ < |m-μ| := (lt_div_iff₀ hNPos).mp hSub
  let g := |m^2-μ^2|
  have hg : g = |m-μ| * |m+μ| := by
    dsimp only [g]
    rw [← abs_mul]
    congr 1
    ring
  have hAdd : μ ≤ |m+μ| := (le_add_of_nonneg_left hm).trans (le_abs_self _)
  have hgLower : δ * μ ≤ g := by
    rw [hg]
    exact mul_le_mul hGap.le hAdd hμ.le (abs_nonneg _)
  have hgPos : 0 < g := (mul_pos hδ hμ).trans_le hgLower
  have hOne : 1 ≤ v⁻¹ * μ := by
    rw [← inv_mul_cancel₀ hv.ne']
    exact mul_le_mul_of_nonneg_left hvμ (inv_nonneg.mpr hv.le)
  have hNum : 1 + |μ| ≤ (1 + v⁻¹) * μ := by
    rw [abs_of_pos hμ, add_mul, one_mul]
    linarith only [hOne]
  let q := (1 + |μ|)/g
  have hq : 0 ≤ q := div_nonneg (add_nonneg zero_le_one (abs_nonneg _)) hgPos.le
  have hqBound : q ≤ L * ((k.s:ℝ)/(N:ℝ)) := calc
    _ ≤ (1 + v⁻¹)/δ := by
      apply (div_le_div_iff₀ hgPos hδ).mpr
      calc
        _ ≤ ((1 + v⁻¹) * μ) * δ := mul_le_mul_of_nonneg_right hNum hδ.le
        _ = (1 + v⁻¹) * (δ * μ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hgLower hV
    _ = _ := by
      dsimp [δ, L]
      field_simp [hD.ne', hNPos.ne', hSPos.ne']
  have hqSq : q^2 ≤ K/(N:ℝ) := calc
    _ ≤ (L * ((k.s:ℝ)/(N:ℝ)))^2 := pow_le_pow_left₀ hq hqBound 2
    _ = L^2 * ((k.s:ℝ)^2/(N:ℝ)^2) := by rw [mul_pow, div_pow]
    _ ≤ L^2 * ((8*(N:ℝ))/(N:ℝ)^2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (stationBandCount_sq_le hN k) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      dsimp only [K]
      rw [pow_two (N:ℝ), mul_div_mul_right _ _ hNPos.ne', mul_div_assoc]
  have hPower : q^(2*r) ≤ (K/(N:ℝ))^r := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hqSq r
  let I := ∫ n : Angle, (A n.val * stationAngularOsc l μ 0 n.val) * Y n.val ∂solid
  have hRaw : g^(2*r) * |I| ≤ M * (1 + |μ|)^(2*r) :=
    hDecay l μ 0 m Y hY hEig hNorm
  have hBound : |I| ≤ M * q^(2*r) := by
    dsimp only [q]
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos hgPos _)).mpr (by simpa only [mul_comm] using hRaw)
  change (N:ℝ)^r * |I| ≤ _
  calc
    _ ≤ (N:ℝ)^r * (M * q^(2*r)) := mul_le_mul_of_nonneg_left hBound (pow_nonneg hNPos.le _)
    _ ≤ (N:ℝ)^r * (M * (K/(N:ℝ))^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower hM) (pow_nonneg hNPos.le _)
    _ = _ := by
      rw [div_pow]
      field_simp [pow_ne_zero r hNPos.ne']

end QG.Scalar.Measurements.Stations
