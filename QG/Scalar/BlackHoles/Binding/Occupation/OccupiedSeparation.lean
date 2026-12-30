import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureGapScale

/-! Uniform radius separation for the active moving release cells. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.Aperture (growth_pos)
open QG.Scalar.Barriers (aperture_growth_pow_small)

namespace QG.Scalar.Binding.OccupiedSeparation

open private scale_le_dyad from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry

/-- At a ready radius the travelling plateau lies inside the outer band,
which lies below the hard part of every active nonempty cell. -/
def Ready (edge R : ℝ) : Prop :=
  ∀ a : Cell, active R a.dyad → a.band.Nonempty →
    (∀ h : ℝ, r a.dyad * h ∈ plateau (r a.dyad) 16 → outerBand R h) ∧
    (∀ h : ℝ, outerBand R h → h ∈ Body.low a.scale) ∧
    edge < a.scale / 25 ∧ 10 ≤ a.scaleIndex

private theorem plateau_outer {R : ℝ} {j : ℕ} (hR : 0 < R) (ha : active R j)
    (hwide : 4 * growth (r j) ^ 16 ≤ R ^ (1 / 8 : ℝ)) {h : ℝ}
    (hh : r j * h ∈ plateau (r j) 16) : outerBand R h := by
  let G := growth (r j) ^ 16
  have hr : 0 < r j := (div_pos hR (by norm_num : (0 : ℝ) < 4)).trans_le ha.1
  have hG : 0 < G := pow_pos (growth_pos hr.le) _
  simp only [plateau, zpow_neg, zpow_natCast] at hh
  change G⁻¹ ≤ r j * h ∧ r j * h ≤ G at hh
  have hh₀ : 0 < h := pos_of_mul_pos_right ((inv_pos.mpr hG).trans_le hh.1) hr.le
  have hlo : (4 * G)⁻¹ ≤ R * h := by
    rw [mul_inv, show (4 : ℝ)⁻¹ * G⁻¹ = G⁻¹ / 4 by ring]
    apply (div_le_iff₀ (show (0 : ℝ) < 4 by norm_num)).mpr
    calc
      G⁻¹ ≤ r j * h := hh.1
      _ ≤ (4 * R) * h := mul_le_mul_of_nonneg_right ha.2 hh₀.le
      _ = R * h * 4 := by ring
  have hhi : R * h ≤ 4 * G := calc
    _ = 4 * ((R / 4) * h) := by ring
    _ ≤ 4 * (r j * h) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ha.1 hh₀.le) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hh.2 (by norm_num)
  have hneg : R ^ (-1 / 8 : ℝ) ≤ R * h := by
    rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.rpow_neg hR.le]
    exact (inv_anti₀ (show 0 < 4 * G by positivity) hwide).trans hlo
  have hpos := hhi.trans hwide
  change R ^ (-9 / 8 : ℝ) ≤ h ∧ h ≤ R ^ (-7 / 8 : ℝ)
  constructor
  · have heq : R ^ (-9 / 8 : ℝ) * R = R ^ (-1 / 8 : ℝ) := by
      nth_rw 2 [← Real.rpow_one R]
      rw [← Real.rpow_add hR]
      norm_num
    apply (mul_le_mul_iff_right₀ hR).mp
    rw [mul_comm R (R ^ (-9 / 8 : ℝ)), heq]
    exact hneg
  · have heq : R ^ (-7 / 8 : ℝ) * R = R ^ (1 / 8 : ℝ) := by
      nth_rw 2 [← Real.rpow_one R]
      rw [← Real.rpow_add hR]
      norm_num
    apply (mul_le_mul_iff_right₀ hR).mp
    rw [mul_comm R (R ^ (-7 / 8 : ℝ)), heq]
    exact hpos

private theorem outer_low {R : ℝ} {a : Cell} (hR : 0 < R) (hpow : 16 ≤ R ^ (1 / 8 : ℝ))
    (ha : active R a.dyad) (hindex : 10 ≤ a.scaleIndex) {h : ℝ}
    (hh : outerBand R h) : h ∈ Body.low a.scale := by
  have hscale : 0 < a.scale := pow_pos (Nat.cast_pos.mpr (by omega : 0 < a.scaleIndex)) 4
  have hle : a.scale ≤ 16 * R := by linarith only [scale_le_dyad hindex, ha.2]
  have hfactor : (16 : ℝ) ^ (3 / 4 : ℝ) ≤ R ^ (1 / 8 : ℝ) := by
    apply le_trans _ hpow
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one 16)
  have hb : a.scale ^ (3 / 4 : ℝ) ≤ R ^ (7 / 8 : ℝ) := calc
    _ ≤ (16 * R) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hscale.le hle (by norm_num)
    _ = (16 : ℝ) ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hR.le
    _ ≤ R ^ (1 / 8 : ℝ) * R ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hR.le _)
    _ = _ := by rw [← Real.rpow_add hR]; norm_num
  refine ⟨(Real.rpow_pos_of_pos hR _).trans_le hh.1, hh.2.trans ?_⟩
  rw [show (-7 / 8 : ℝ) = -(7 / 8) by ring, show (-3 / 4 : ℝ) = -(3 / 4) by ring,
    Real.rpow_neg hR.le, Real.rpow_neg hscale.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hscale _) hb

/-- A single outer-radius threshold gives all four separations on every active cell. -/
theorem eventually_ready (edge : ℝ) : ∀ᶠ R : ℝ in atTop, Ready edge R := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (aperture_growth_pow_small 16 (c := 1 / 16) (by norm_num) (show (0 : ℝ) < 1 / 8 by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (edge * 25)
  have hpow : ∀ᶠ R : ℝ in atTop, 16 ≤ R ^ (1 / 8 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop 16
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 * L),
    MovingMesh.eventually_active_scaleIndex_ge (max 10 N), hpow] with R hR hRL hindex hpow
  intro a ha _
  have hR₀ := zero_lt_one.trans_le hR
  have hr : 0 < r a.dyad := (div_pos hR₀ (by norm_num : (0 : ℝ) < 4)).trans_le ha.1
  have hbound := hL (r a.dyad) (by linarith only [hRL, ha.1])
  have hcompare : (r a.dyad) ^ (1 / 8 : ℝ) ≤ 4 * R ^ (1 / 8 : ℝ) := calc
    _ ≤ (4 * R) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hr.le ha.2 (by norm_num)
    _ = (4 : ℝ) ^ (1 / 8 : ℝ) * R ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hR₀.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one 4)) (Real.rpow_nonneg hR₀.le _)
  have hwide : 4 * growth (r a.dyad) ^ 16 ≤ R ^ (1 / 8 : ℝ) := by
    linarith only [hbound, hcompare]
  have hi : 10 ≤ a.scaleIndex := (le_max_left 10 N).trans (hindex a ha)
  refine ⟨fun h hh => plateau_outer hR₀ ha hwide hh, fun h hh => outer_low hR₀ hpow ha hi hh, ?_, hi⟩
  apply (lt_div_iff₀ (show (0 : ℝ) < 25 by norm_num)).mpr
  refine hN.trans_le ((Nat.cast_le.mpr ((le_max_right 10 N).trans (hindex a ha))).trans ?_)
  have hi₁ : (1 : ℝ) ≤ (a.scaleIndex : ℝ) := by exact_mod_cast (show 1 ≤ a.scaleIndex by omega)
  change (a.scaleIndex : ℝ) ≤ (a.scaleIndex : ℝ) ^ 4
  simpa only [pow_one] using pow_le_pow_right₀ hi₁ (by norm_num : (1 : ℕ) ≤ 4)

end QG.Scalar.Binding.OccupiedSeparation
