import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable

/-! The physical angular defect on the exact finite-shell active set. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Scattering (norm_unitDirection_le_one)
open private trialTheta_range from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem shell_angular_bounds (c : Constants) (F : Profiles) (j : ℕ) {r : ℝ}
    (hr : 0 < r) {n : ℕ} (k : Shell n) :
    let P := freeTotal c.hbar k
    let V₀ := V c F j r k
    let B := vectorV c F j r k
    ‖B‖ ≤ V₀ ∧ V₀ + ‖B‖ ≤ 2 * (P.1 / (c.mass * r)) ∧
      V₀ - ‖B‖ ≤ (P.1 - ‖P.2‖) / (c.mass * r) := by
  intro P V₀ B
  let s := c.mass * r
  let weight (l : Fin n) := legEnergy c (k l) / r
  let cut (l : Fin n) := weight l * theta F j (omega c r (k l)) ^ 2
  let rest (l : Fin n) := weight l - cut l
  let C : Space3 := ∑ l, rest l • unitDirection (k l)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hs : 0 < s := mul_pos hm hr
  have hWeight (l : Fin n) : 0 ≤ weight l :=
    div_nonneg (div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hm.le) hr.le
  have hCut (l : Fin n) : 0 ≤ cut l := mul_nonneg (hWeight l) (sq_nonneg _)
  have hRest (l : Fin n) : 0 ≤ rest l := by
    have hθ := trialTheta_range F j (omega c r (k l))
    have hsq : theta F j (omega c r (k l)) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hθ.1 hθ.2 2
    exact sub_nonneg.mpr (mul_le_of_le_one_right (hWeight l) hsq)
  have hSplit (l : Fin n) : cut l + rest l = weight l := by
    dsimp only [rest]
    ring
  have hNorm (w : Fin n → ℝ) (hw : ∀ l, 0 ≤ w l) :
      ‖∑ l, w l • unitDirection (k l)‖ ≤ ∑ l, w l := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw l)]
    exact mul_le_of_le_one_right (hw l) (norm_unitDirection_le_one (k l))
  have hV : V₀ = ∑ l, cut l := by
    dsimp only [V₀, V, weightedEnergy, cut, weight]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hB : B = ∑ l, cut l • unitDirection (k l) := by
    dsimp only [B, vectorV]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_smul]
    congr 1
    dsimp only [cut, weight]
    ring
  have hC : ‖C‖ ≤ ∑ l, rest l := hNorm rest hRest
  have hBV : ‖B‖ ≤ V₀ := by rw [hB, hV]; exact hNorm cut hCut
  have hEnergy : P.1 / s = V₀ + ∑ l, rest l := by
    rw [hV, ← Finset.sum_add_distrib]
    simp only [hSplit, weight, legEnergy, div_div, P, s, freeTotal_time, Finset.sum_div]
  have hFullLeg (l : Fin n) : weight l • unitDirection (k l) = (s⁻¹ * c.hbar) • k l := by
    by_cases hk : k l = 0
    · simp [hk, unitDirection]
    unfold weight legEnergy unitDirection
    rw [smul_smul]
    congr 1
    dsimp only [s]
    field_simp [hm.ne', hr.ne', norm_ne_zero_iff.mpr hk]
  have hTotal : s⁻¹ • P.2 = B + C := by
    rw [hB]
    change s⁻¹ • (freeTotal c.hbar k).2 = _ + ∑ l, rest l • unitDirection (k l)
    rw [freeTotal_space, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_smul, ← add_smul, hSplit, hFullLeg]
  have hMomentum : ‖P.2‖ / s ≤ ‖B‖ + ∑ l, rest l := by
    have hNormTotal : ‖s⁻¹ • P.2‖ = ‖P.2‖ / s := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), div_eq_mul_inv, mul_comm]
    rw [← hNormTotal, hTotal]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hC)
  have hRestEnergy : 0 ≤ ∑ l, rest l := Finset.sum_nonneg fun l _ => hRest l
  refine ⟨hBV, ?_, ?_⟩
  · linarith only [hBV, hEnergy, hRestEnergy]
  · change V₀ - ‖B‖ ≤ (P.1 - ‖P.2‖) / s
    rw [sub_div]
    linarith only [hEnergy, hMomentum]

/-- Every active dyad has a physical energy-flux defect that pays for
its stage width times the physical energy. -/
theorem high_angular_shell {c : Constants} {x : Realized c} {W : Windows} {a : ℝ}
    {m n i : ℕ} (A : Data x W a m) {k : Shell n}
    (h : dyadRegion c W A.profiles a A.carrierStart i k) :
    let P := freeTotal c.hbar k
    let j := W.stage (scale i)
    A.profiles.epsilon j * P.1 ≤ 4 * a ^ 2 * (P.1 - ‖P.2‖) := by
  intro P j
  let r := scale i
  let s := c.mass * r
  let δ := P.1 - ‖P.2‖
  let V₀ := V c A.profiles j r k
  let B := vectorV c A.profiles j r k
  have hr : 0 < r := by unfold r scale; positivity
  have hCone : ‖P.2‖ ≤ P.1 := freeTotal_mem_cone (hbar := c.hbar) c.quantum.le k
  have hE : 0 ≤ P.1 := (norm_nonneg _).trans hCone
  have hδ : 0 ≤ δ := sub_nonneg.mpr hCone
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) hr
  have hEnergy : P.1 / s ≤ 2 * a := by
    have hUpper := h.2.2.2.1.2
    change P.1 / c.mass / r ≤ 2 * a at hUpper
    simpa only [div_div] using hUpper
  obtain ⟨hVB, hSum, hSub⟩ := shell_angular_bounds c A.profiles j hr k
  have hDefect : D c A.profiles j r k ≤ 2 * (P.1 / s) * (δ / s) := by
    change V₀ ^ 2 - ‖B‖ ^ 2 ≤ _
    rw [sq_sub_sq]
    exact mul_le_mul hSum hSub (sub_nonneg.mpr hVB)
      (mul_nonneg (by norm_num) (div_nonneg hE hs.le))
  have hAngular : 2 * A.profiles.epsilon j ≤ 2 * (P.1 / s) * (δ / s) :=
    h.2.2.2.2.2.trans hDefect
  have hWidth : A.profiles.epsilon j ≤ P.1 / s * (δ / s) := by
    linarith only [hAngular]
  calc
    _ ≤ (P.1 / s * (δ / s)) * P.1 := mul_le_mul_of_nonneg_right hWidth hE
    _ = (P.1 / s) ^ 2 * δ := by ring
    _ ≤ (2 * a) ^ 2 * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hE hs.le) hEnergy 2) hδ
    _ = _ := by change _ = 4 * a ^ 2 * δ; ring

/-- At the stated energy and momentum widths every exact active dyad
would violate the angular bound for its stage on the center's near list. -/
theorem high_angular_outside {c : Constants} {x : Realized c} {W : Windows} {a : ℝ}
    {m : ℕ} (A : Data x W a m) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℝ) (P₀ : Space3),
      L ^ (99/100 : ℝ) / 4 ≤ d → d - ‖P₀‖ ≤ L ^ (95/100 : ℝ) →
      (∀ i : ℕ, d / 4 ≤ c.mass * a * scale i → c.mass * a * scale i ≤ 4 * d →
        L ^ (-1/100 : ℝ) ≤ A.profiles.epsilon (W.stage (scale i))) →
      ∀ (n : ℕ) (k : Shell n),
        |(freeTotal c.hbar k).1 - d| ≤ L ^ (9/10 : ℝ) →
        ‖(freeTotal c.hbar k).2 - P₀‖ ≤ L ^ (9/10 : ℝ) →
        k ∉ activeSet c W A.profiles a A.carrierStart m n := by
  have hLarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/100)).eventually_ge_atTop 8
  have hPrice := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/100)).eventually_gt_atTop
    (96 * a ^ 2)
  filter_upwards [eventually_ge_atTop (1:ℝ), hLarge, hPrice] with L hL hLarge hPrice
  intro d P₀ hd hGap hWidths n k hClose hSpatial hActive
  obtain ⟨i, _, hi⟩ := hActive
  let P := freeTotal c.hbar k
  let s := c.mass * scale i
  have hL₀ := zero_lt_one.trans_le hL
  have hs : 0 < s :=
    mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) (by unfold scale; positivity)
  have hPower : L ^ (9/10 : ℝ) ≤ L ^ (95/100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hSlack : L ^ (9/10 : ℝ) ≤ d / 2 := by
    have hPay : 8 * L ^ (9/10 : ℝ) ≤ L ^ (99/100 : ℝ) := calc
      _ ≤ L ^ (9/100 : ℝ) * L ^ (9/10 : ℝ) :=
        mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hL₀.le _)
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
    linarith only [hd, hPay]
  have hDiff := abs_le.mp hClose
  change -L ^ (9/10 : ℝ) ≤ P.1 - d ∧ P.1 - d ≤ L ^ (9/10 : ℝ) at hDiff
  have hEnergyLo : d / 2 ≤ P.1 := by linarith only [hDiff.1, hSlack]
  have hEnergyHi : P.1 ≤ 2 * d := by
    linarith only [hDiff.2, hSlack, Real.rpow_nonneg hL₀.le (9/10 : ℝ)]
  have hRegion : P.1 / s ∈ Icc (a/2) (2*a) := by
    have hBand := hi.2.2.2.1
    change P.1 / c.mass / scale i ∈ Icc (a/2) (2*a) at hBand
    simpa only [div_div] using hBand
  have hNearLo : d / 4 ≤ c.mass * a * scale i := by
    have hUpper := (div_le_iff₀ hs).mp hRegion.2
    change P.1 ≤ 2 * a * (c.mass * scale i) at hUpper
    linarith only [hEnergyLo, hUpper]
  have hNearHi : c.mass * a * scale i ≤ 4 * d := by
    have hLower := (le_div_iff₀ hs).mp hRegion.1
    change a / 2 * (c.mass * scale i) ≤ P.1 at hLower
    linarith only [hEnergyHi, hLower]
  have hTriangle : ‖P₀‖ ≤ ‖P.2‖ + L ^ (9/10 : ℝ) := calc
    ‖P₀‖ = ‖P.2 - (P.2 - P₀)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖P.2‖ + ‖P.2 - P₀‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl hSpatial
  have hDefect : P.1 - ‖P.2‖ ≤ 3 * L ^ (95/100 : ℝ) := by
    linarith only [hDiff.2, hTriangle, hGap, hPower]
  have hEnergy : L ^ (99/100 : ℝ) / 8 ≤ P.1 := by
    linarith only [hd, hEnergyLo]
  have hE : 0 ≤ P.1 := (div_nonneg (Real.rpow_nonneg hL₀.le _) (by norm_num)).trans hEnergy
  have hLower : L ^ (98/100 : ℝ) / 8 ≤ A.profiles.epsilon (W.stage (scale i)) * P.1 := calc
    _ = L ^ (-1/100 : ℝ) * (L ^ (99/100 : ℝ) / 8) := by
      rw [← mul_div_assoc, ← Real.rpow_add hL₀]
      norm_num
    _ ≤ L ^ (-1/100 : ℝ) * P.1 :=
      mul_le_mul_of_nonneg_left hEnergy (Real.rpow_nonneg hL₀.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hWidths i hNearLo hNearHi) hE
  have hUpper : 4 * a ^ 2 * (P.1 - ‖P.2‖) < L ^ (98/100 : ℝ) / 8 := calc
    _ ≤ 4 * a ^ 2 * (3 * L ^ (95/100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hDefect (by positivity)
    _ = (96 * a ^ 2) * L ^ (95/100 : ℝ) / 8 := by ring
    _ < L ^ (3/100 : ℝ) * L ^ (95/100 : ℝ) / 8 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hPrice (Real.rpow_pos_of_pos hL₀ _))
        (by norm_num)
    _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  exact (not_lt_of_ge (hLower.trans (high_angular_shell A hi))) hUpper

end QG.Scalar.Fields
