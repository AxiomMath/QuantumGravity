import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Integration.Operations.DyadicStageSelection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform scale prices for the nearby position transfer and the grid test. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH QG.Scalar.Laboratory
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- One dyadic price works on the entire meeting range and can be chosen
before the lower bound on the dyad index. -/
theorem broad_position_scale (c : Constants) {p : ℝ} (_hp : 0 < p) :
    ∃ (q : ℕ) (u : ℝ), 0 < u ∧ ∀ j₁ : ℕ, ∀ᶠ l : ℝ in atTop, ∀ j,
      l^(99/100 : ℝ)/32 ≤ c.mass*r j → c.mass*r j ≤ 32*l →
        j₁ ≤ j ∧ l^(-u) ≤ ((r j)^q)⁻¹ ∧ 20*(r j)^29*((r j)^q)⁻¹ ≤ l^(-p) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2*(p+1))
  let q := 29+k
  have hq : 0 < q := by dsimp only [q]; omega
  refine ⟨q, 2*(q:ℝ), by positivity, fun j₁ => ?_⟩
  have hm := mass_pos c
  filter_upwards [eventually_ge_atTop (20 : ℝ), eventually_ge_atTop (32/c.mass),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop (r j₁),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 49/100)).eventually_ge_atTop (32*c.mass)]
    with l h20 hCap hStart hLower
  intro j hLeft hRight
  have hl : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 20).trans h20
  have hl₀ := zero_lt_one.trans_le hl
  have hr := radialDyad_pos j
  have hRoot := Real.rpow_pos_of_pos hl₀ (1/2 : ℝ)
  have hLo : l^(1/2 : ℝ) ≤ r j := by
    apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0 : ℝ) < 32) hm)).mp
    calc
      (32*c.mass) * l^(1/2 : ℝ) ≤ l^(49/100 : ℝ) * l^(1/2 : ℝ) :=
        mul_le_mul_of_nonneg_right hLower hRoot.le
      _ = l^(99/100 : ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ ≤ c.mass*r j*32 := (div_le_iff₀ (by norm_num : (0:ℝ) < 32)).mp hLeft
      _ = (32*c.mass)*r j := by ring
  have hHi : r j ≤ l^2 := by
    apply (mul_le_mul_iff_right₀ hm).mp
    calc
      c.mass*r j ≤ 32*l := hRight
      _ ≤ (c.mass*l)*l := mul_le_mul_of_nonneg_right
        (by simpa only [mul_comm] using (div_le_iff₀ hm).mp hCap) hl₀.le
      _ = c.mass*l^2 := by ring
  refine ⟨radialDyad_strictMono.le_iff_le.mp (hStart.trans hLo), ?_, ?_⟩
  · calc
      _ = ((l^2)^q)⁻¹ := by
        rw [Real.rpow_neg hl₀.le, Real.rpow_mul_natCast hl₀.le, Real.rpow_two]
      _ ≤ _ := inv_anti₀ (pow_pos hr q) (pow_le_pow_left₀ hr.le hHi q)
  · have hInv : ((r j)^k)⁻¹ ≤ l^(-((k:ℝ)/2)) := calc
      _ ≤ ((l^(1/2:ℝ))^k)⁻¹ :=
        inv_anti₀ (pow_pos hRoot k) (pow_le_pow_left₀ hRoot.le hLo k)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hl₀.le, Real.rpow_neg hl₀.le,
          show (1/2 : ℝ)*(k:ℝ) = (k:ℝ)/2 by ring]
    calc
      _ = 20*((r j)^k)⁻¹ := by dsimp only [q]; rw [pow_add]; field_simp [hr.ne']
      _ ≤ 20*l^(-((k:ℝ)/2)) := mul_le_mul_of_nonneg_left hInv (by norm_num)
      _ ≤ 20*l^(-(p+1)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hk])) (by norm_num)
      _ ≤ l*l^(-(p+1)) := mul_le_mul_of_nonneg_right h20 (Real.rpow_nonneg hl₀.le _)
      _ = l^(-p) := by
        calc
          _ = l^(1:ℝ)*l^(-(p+1)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hl₀]; congr 1; ring

/-- The additive grid tolerance and the two energy bounds hold uniformly
throughout the prescribed interval of laboratory energies. -/
theorem broad_grid_scale (c : Constants) (K : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {d e : ℝ},
      l^(99/100 : ℝ)/4 ≤ d → d ≤ 2*l → |e-d| ≤ d/100 →
      let t := l*(e/c.mass)/8
      K ≤ d ∧ t + 2*(6*c.hbar*l/c.mass) ≤ 3*t/2 ∧
        ∀ z ∈ newtonColourBand d 4, 9*(e/c.mass)/10 ≤ z/c.mass ∧
          z/c.mass ≤ l^(101/100 : ℝ) := by
  have hm := mass_pos c
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).eventually_ge_atTop (4*max K (200*c.hbar)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop (3/c.mass)]
    with l hl hMin hMax
  intro d e hLo hHi hClose t
  have hl₀ := zero_lt_one.trans_le hl
  have hd₀ : 0 ≤ d :=
    (div_nonneg (Real.rpow_nonneg hl₀.le _) (by norm_num)).trans hLo
  have hd : max K (200*c.hbar) ≤ d :=
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr (by simpa only [mul_comm] using hMin)).trans hLo
  have ⟨heLo, heHi⟩ := abs_le.mp hClose
  have he : 192*c.hbar ≤ e := by
    linarith only [heLo, (le_max_right K (200*c.hbar)).trans hd, c.quantum]
  have ht : 2*(6*c.hbar*l/c.mass) ≤ t/2 := calc
    _ = ((192*c.hbar)*(l/c.mass))/16 := by ring
    _ ≤ (e*(l/c.mass))/16 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (div_nonneg hl₀.le hm.le)) (by norm_num)
    _ = _ := by dsimp only [t]; ring
  refine ⟨(le_max_left _ _).trans hd, by linarith only [ht], ?_⟩
  intro z hz
  change d - 4 * (d/1000) ≤ z ∧ z ≤ d + 4 * (d/1000) at hz
  constructor
  · calc
      _ = (9*e/10)/c.mass := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [heHi, hz.1, hd₀]) hm.le
  · have hzHi : z ≤ 3*l := by linarith only [hz.2, hHi, hl₀]
    calc
      _ ≤ (3*l)/c.mass := div_le_div_of_nonneg_right hzHi hm.le
      _ = (3/c.mass)*l := by ring
      _ ≤ l^(1/100 : ℝ)*l := mul_le_mul_of_nonneg_right hMax hl₀.le
      _ = l^(1/100 : ℝ)*l^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hl₀]; norm_num

end QG.Scalar.Dynamics.Radiation
