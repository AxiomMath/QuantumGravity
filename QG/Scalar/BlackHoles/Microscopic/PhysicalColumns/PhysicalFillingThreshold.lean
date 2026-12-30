import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeFilling
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPriceChart

/-! The exact canonical chart gives the filling room uniformly for large mass. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding
open scoped Topology InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFillingThreshold

open PhysicalFillingGeometry PhysicalLargeFilling
open QG.Canonical.BodyPlacement (nearestScale)
open PressureFillingPriceChart (price_kappa_pos priceTarget_charge)
open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower
open private marker_rpow from QG.Scalar.BlackHoles.Binding.MovingFibres.MarkerSupport

variable {b : Radius} (p : Body.Calibration b)

private def coefficient (z : ℝ) : ℝ := (z / Body.kappa p true) ^ (8/3:ℝ) / 2

private theorem coefficient_pos {z : ℝ} (hz : 0 < z) : 0 < coefficient p z :=
  half_pos (Real.rpow_pos_of_pos (div_pos hz (price_kappa_pos p true)) _)

private theorem coefficient_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    coefficient p u ≤ coefficient p v :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow
    (div_nonneg hu (price_kappa_pos p true).le)
    (div_le_div_of_nonneg_right huv (price_kappa_pos p true).le) (by norm_num)) (by norm_num)

private theorem leg_eq {m : ℝ} (hm : 0 < m) {q : ℕ} (hq : 0 < q)
    (ha : scale q = nearestScale m) :
    legEnergy q (target p m) = coefficient p (m / scale q) * (scale q)^(-1/3:ℝ) := by
  have hA : 0 < scale q := pow_pos (Nat.cast_pos.mpr hq) _
  have hκ := price_kappa_pos p true
  have h8 : (q : ℝ)^8 = (scale q)^2 := by simp [scale, ← pow_mul]
  have hd : m / Body.kappa p true = m / scale q / Body.kappa p true * scale q := by
    field_simp
  have he : (scale q) ^ (8/3:ℝ) = (scale q) ^ (-1/3:ℝ) * (scale q) ^ (3:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hA]
    congr 1
    norm_num
  rw [legEnergy, target, ← ha, h8, hd, Real.mul_rpow
    (div_nonneg (div_nonneg hm.le hA.le) hκ.le) hA.le, he, coefficient]
  field_simp

private theorem scaled_lt {A L K u v : ℝ} (hA : 0 < A)
    (h : L < K * A ^ (v - u)) : L * A ^ u < K * A ^ v := by
  have he : A ^ (v - u) * A ^ u = A ^ v := by rw [← Real.rpow_add hA, sub_add_cancel]
  simpa only [mul_assoc, he] using mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hA u)

private theorem marker_separated {q : ℕ} (hq : 0 < q)
    (hlarge : (31/20 : ℝ) < (scale q)^(1/10:ℝ)) : Bands q := by
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hA : 0 < scale q := pow_pos hq₀ _
  have hA₁ : 1 ≤ scale q := one_le_pow₀ (by exact_mod_cast hq)
  obtain ⟨h₂, h₃, _⟩ := marker_rpow hq₀.le
  have hpow (t : ℝ) (ht : t ≤ -1/2) : (scale q)^t ≤ (scale q)^(-1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA₁ ht
  have hscaled := scaled_lt (L := 31/20) (K := 1) (u := -1/2) (v := -2/5) hA (by
    rw [show (-2/5 - -1/2 : ℝ) = 1/10 by norm_num, one_mul]
    exact hlarge)
  refine ⟨hq, fun e he => ?_⟩
  have he' : e ≤ (31/20 : ℝ) * (scale q)^(-1/2:ℝ) := by
    rcases he with ⟨copy, hcopy⟩ | hsecond
    · have hu := (marker_outer_window hq₀ copy hcopy).2.le
      rw [show 11 / (20 * (q : ℝ)^3) = (11/20) * (1/(q : ℝ)^3) by ring] at hu
      change (scale q)^(-1/2:ℝ) = _ at h₂
      change (scale q)^(-3/4:ℝ) = _ at h₃
      rw [← h₂, ← h₃] at hu
      linarith only [hu, hpow (-3/4) (by norm_num)]
    · have hu := (abs_le.mp hsecond).2
      have hp := hpow (-3/5) (by norm_num)
      have hNon := Real.rpow_nonneg hA.le (-1/2:ℝ)
      linarith only [hu, hp, hNon]
  exact he'.trans_lt (by simpa only [one_mul] using hscaled)

private theorem nearest_attains {m : ℝ} (hm : 0 ≤ m) : ∃ q : ℕ, scale q = nearestScale m := by
  rw [QG.Scalar.Binding.nearestScale_eq hm]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- One physical mass floor suffices for marker separation, the calibrated
balanced seed, and a quadratic particle cap with (C ge 11). -/
theorem eventually_room {C : ℝ} (hC : 11 ≤ C) :
    ∀ᶠ m : ℝ in atTop, ∃ q : ℕ, Room p m C q := by
  let lo := coefficient p (1/2)
  let hi := coefficient p 2
  have hlo : 0 < lo := coefficient_pos p (by norm_num)
  have hs : Tendsto nearestScale atTop atTop := (PressureFillingPriceChart.priceChart_ratio_limits p true).1
  have hb (t : ℝ) (ht : 0 < t) (z : ℝ) :
      ∀ᶠ m : ℝ in atTop, z < (nearestScale m)^t :=
    ((tendsto_rpow_atTop ht).comp hs).eventually_gt_atTop z
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs.eventually_gt_atTop (0 : ℝ),
    nearestScale_div_tendsto.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num),
    nearestScale_div_tendsto.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    hb (1/15) (by norm_num) lo⁻¹, hb (1/12) (by norm_num) hi,
    hb (1/10) (by norm_num) (31/20)] with m hm hA hRatioL hRatioU hLo hHi hMarker
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  obtain ⟨q, hq⟩ := nearest_attains hm₀.le
  rw [← hq] at hA hRatioL hRatioU hLo hHi hMarker
  have hq₀ : 0 < q := by
    by_contra! h
    have hqz : q = 0 := Nat.eq_zero_of_le_zero h
    simp [hqz, scale] at hA
  have hmL : 1/2 ≤ m / scale q := (le_div_iff₀ hA).mpr (by
    have ht := (div_lt_iff₀ hm₀).mp hRatioU
    linarith only [ht])
  have hmU : m / scale q ≤ 2 := (div_le_iff₀ hA).mpr (by
    have ht := (lt_div_iff₀ hm₀).mp hRatioL
    linarith only [ht])
  have hcl : lo ≤ coefficient p (m / scale q) := coefficient_mono p (by norm_num) hmL
  have hch : coefficient p (m / scale q) ≤ hi := coefficient_mono p (div_nonneg hm₀.le hA.le) hmU
  refine ⟨q, hq, marker_separated hq₀ hMarker, ?_, ?_⟩
  · rw [fillingWindow, leg_eq p hm₀ hq₀ hq]
    constructor
    · have ht : 1 < lo * (scale q)^(1/15:ℝ) := calc
        1 = lo * lo⁻¹ := (mul_inv_cancel₀ hlo.ne').symm
        _ < _ := mul_lt_mul_of_pos_left hLo hlo
      have he := scaled_lt (L := 1) (K := lo) (u := -2/5) (v := -1/3) hA (by
        rw [show (-1/3 - -2/5 : ℝ) = 1/15 by norm_num]
        exact ht)
      simpa only [one_mul] using he.trans_le (mul_le_mul_of_nonneg_right hcl
        (Real.rpow_nonneg hA.le _))
    · have he := scaled_lt (L := hi) (K := 1) (u := -1/3) (v := -1/4) hA (by
        rw [show (-1/4 - -1/3 : ℝ) = 1/12 by norm_num, one_mul]
        exact hHi)
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hch
        (Real.rpow_nonneg hA.le _)).trans_lt he
  · have hA' := (div_lt_iff₀ hm₀).mp hRatioU
    have hsq := pow_le_pow_left₀ hA.le hA'.le 2
    have hmSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hm 2
    have h8 : (q : ℝ)^8 = (scale q)^2 := by simp [scale, ← pow_mul]
    simp only [size, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h8]
    calc
      (scale q)^2 * 2 + 3 ≤ 11*m^2 := by nlinarith only [hsq, hmSq]
      _ ≤ C*m^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)

theorem eventually_families {c : Constants} (x : Realized c) {C : ℝ} (hC : 11 ≤ C) :
    ∀ᶠ m : ℝ in atTop, ∀ (τ : ℝ) (N : ℕ),
      ∃ v : Fin N → x.H.E, (∀ j, BodyPlacement.Filling x p m τ C (v j)) ∧
        ∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 := by
  filter_upwards [eventually_room p hC, eventually_gt_atTop (0:ℝ)] with m hR hm τ N
  obtain ⟨_, R⟩ := hR
  exact family x p R hm (by linarith)

end QG.Scalar.Microscopic.PhysicalFillingThreshold
