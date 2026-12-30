import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnKernel
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

/-! The response kernel on the momentum plane with two strong energy inputs. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering
open private turn_spin_bound from QG.Scalar.Laboratory.Newton.Shear.NewtonTurnKernel
open private le_responseMinRadius from QG.Scalar.Fields.Probes.Moments.ResponseWeightedSymbol
open private strongWeight from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

set_option autoImplicit false

private def energyFactor (c : Constants) (p : Space3) : ℝ :=
  Real.sqrt (c.hbar * ‖p‖)

private def strongEnergyFactor (c : Constants) (p : Space3) : ℝ :=
  energyFactor c p * bracket p ^ 2

private theorem strongEnergyFactor_pos (c : Constants) {p : Space3} (hp : 0 < ‖p‖) :
    0 < strongEnergyFactor c p := by
  have hbar := c.quantum
  unfold strongEnergyFactor energyFactor bracket
  positivity

private theorem small_leg_product {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxz : x ≤ z) (hyxz : y ≤ x + z) :
    y * x ≤ 2 * z * min x (min y z) := by
  have hz := hx.trans hxz
  have hY : y ≤ 2 * z := by linarith
  rcases min_choice x (min y z) with h | h
  · rw [h]
    exact mul_le_mul_of_nonneg_right hY hx
  rw [h]
  rcases min_choice y z with h' | h'
  · rw [h', mul_comm y x]
    exact mul_le_mul_of_nonneg_right (by linarith) hy
  · rw [h']
    exact (mul_le_mul_of_nonneg_right hY hx).trans (mul_le_mul_of_nonneg_left hxz (by positivity))

private theorem energy_ratio_le (c : Constants) {x y z : Space3} {m : ℝ}
    (hx : 0 < ‖x‖) (hz : 0 < ‖z‖) (hm : 0 < m)
    (hRadius : ‖y‖ * ‖x‖ ≤ 2 * ‖z‖ * m) :
    (energyFactor c y / (strongEnergyFactor c x * strongEnergyFactor c z)) / Real.sqrt m ≤
      2 / Real.sqrt c.hbar * trialShearLegWeight x := by
  have hbar := c.quantum
  have hRoot : Real.sqrt ‖y‖ * Real.sqrt ‖x‖ ≤ 2 * (Real.sqrt ‖z‖ * Real.sqrt m) := by
    rw [← Real.sqrt_mul (norm_nonneg _), ← Real.sqrt_mul hz.le,
      ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ 2 * ‖z‖ * m := hRadius
      _ ≤ _ := by nlinarith only [mul_nonneg hz.le hm.le]
  have hRatio : Real.sqrt ‖y‖ / (Real.sqrt ‖x‖ * Real.sqrt ‖z‖ * Real.sqrt m) ≤ 2 / ‖x‖ := by
    apply (div_le_div_iff₀ (by positivity) hx).2
    calc
      _ = (Real.sqrt ‖y‖ * Real.sqrt ‖x‖) * Real.sqrt ‖x‖ := by
        rw [mul_assoc, Real.mul_self_sqrt hx.le]
      _ ≤ (2 * (Real.sqrt ‖z‖ * Real.sqrt m)) * Real.sqrt ‖x‖ :=
        mul_le_mul_of_nonneg_right hRoot (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hOne (p : Space3) : 1 ≤ bracket p ^ 2 := by
    rw [bracket, Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hProd : bracket x ^ 2 ≤ bracket x ^ 2 * bracket z ^ 2 :=
    le_mul_of_one_le_right (by positivity) (hOne z)
  have hScale :
      (Real.sqrt c.hbar * Real.sqrt ‖y‖ /
        (Real.sqrt c.hbar * Real.sqrt ‖x‖ * bracket x ^ 2 *
          (Real.sqrt c.hbar * Real.sqrt ‖z‖ * bracket z ^ 2))) / Real.sqrt m =
      (Real.sqrt c.hbar)⁻¹ * (Real.sqrt ‖y‖ / (Real.sqrt ‖x‖ * Real.sqrt ‖z‖ * Real.sqrt m)) *
        (bracket x ^ 2 * bracket z ^ 2)⁻¹ := by
    field_simp
  rw [strongEnergyFactor, strongEnergyFactor, energyFactor, energyFactor, energyFactor,
    Real.sqrt_mul hbar.le, Real.sqrt_mul hbar.le, Real.sqrt_mul hbar.le, hScale]
  calc
    _ ≤ (Real.sqrt c.hbar)⁻¹ * (2 / ‖x‖) * (bracket x ^ 2)⁻¹ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hRatio (by positivity))
        (inv_anti₀ (zero_lt_one.trans_le (hOne x)) hProd) (by positivity) (by positivity)
    _ = _ := by
      unfold trialShearLegWeight strongWeight
      rw [bracket, Real.sq_sqrt (by positivity)]
      simp only [mul_inv_rev, div_eq_mul_inv]
      ring

/-- A uniform spin-integral estimate on the Lebesgue momentum plane.
The two outer inputs carry the order-two strong energy norm. -/
theorem newton_hit_spin_energy (c : Constants) :
    ∃ P ≥ (0:ℝ), ∀ (a b d : Component) {K : Shell 3 → ℂ} {C : ℝ},
      0 ≤ C → Measurable K →
      (∀ k, (∑ j, k j = 0) → ‖K k‖ ≤ C / Real.sqrt (responseMinRadius k)) →
      ∀ {f g h : Amp}, X 2 (toEnergy c f) → Amplitude g → X 2 (toEnergy c h) →
        ‖∫ p, spinTriple a b d K f (toEnergy c g) h p‖ ≤
          C * P * xNorm 2 (toEnergy c f) * normAmp g * xNorm 2 (toEnergy c h) := by
  let M := trialShearLegWeight
  let B := 2 / Real.sqrt c.hbar
  refine ⟨3 * B * Real.sqrt (∫ k, M k ^ 2), by positivity, ?_⟩
  intro a b d K C hC hK hb f g h hf hg hh
  let S (k : Shell 3) : ℂ := K k * ↑(energyFactor c (k 1) /
    (strongEnergyFactor c (k 0) * strongEnergyFactor c (k 2)))
  have hS : Measurable S := by
    unfold S strongEnergyFactor energyFactor bracket
    fun_prop
  have hPlane (p : Space3 × Space3) : ∑ j, planeTriple p j = 0 := by
    rw [Fin.sum_univ_three]
    change p.1 + p.2 + (-p.1 - p.2) = 0
    abel
  have hMin (k : Shell 3) : 0 ≤ responseMinRadius k :=
    le_responseMinRadius.mpr fun _ => norm_nonneg _
  have hZero (k : Shell 3) (hk : ∑ j, k j = 0) (hr : responseMinRadius k = 0) : K k = 0 := by
    have h := hb k hk
    rw [hr, Real.sqrt_zero, div_zero] at h
    exact norm_le_zero_iff.mp h
  have hPos (k : Shell 3) (hm : 0 < responseMinRadius k) (i : Fin 3) : 0 < ‖k i‖ :=
    hm.trans_le (le_responseMinRadius.mp le_rfl i)
  have hEq : (∫ p, spinTriple a b d K f (toEnergy c g) h p) =
      ∫ p, spinTriple a b d S (xWeight 2 (toEnergy c f)) g (xWeight 2 (toEnergy c h)) p := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      let k := planeTriple p
      rcases (hMin k).eq_or_lt with hz | hz
      · have hZ := hZero k (hPlane p) hz.symm
        simp only [spinTriple, ← show k = planeTriple p from rfl, S, hZ, zero_mul]
      have hne (i : Fin 3) : (strongEnergyFactor c (k i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (strongEnergyFactor_pos c (hPos k hz i)).ne'
      have hWeight (u : Amp) (q : Space3) (s : Component) :
          xWeight 2 (toEnergy c u) q s = (strongEnergyFactor c q : ℂ) * u q s := by
        simp only [xWeight, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
          strongEnergyFactor, energyFactor, Complex.ofReal_mul]
        ring
      simp only [spinTriple, hWeight]
      simp only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
        ← show k = planeTriple p from rfl, S, Complex.ofReal_div, Complex.ofReal_mul]
      change _ = K k * ((energyFactor c (k 1) : ℂ) /
        ((strongEnergyFactor c (k 0) : ℂ) * (strongEnergyFactor c (k 2) : ℂ))) *
        ((strongEnergyFactor c (k 0) : ℂ) * f p.1 a) * g p.2 b *
        ((strongEnergyFactor c (k 2) : ℂ) * h (-p.1 - p.2) d)
      change K k * f p.1 a * ((energyFactor c (k 1) : ℂ) * g p.2 b) * h (-p.1 - p.2) d = _
      field_simp [hne]
  let D := C * B
  have hD : 0 ≤ D := by positivity
  have hBound (p : Space3 × Space3) :
      ‖S (planeTriple p)‖ ≤ D * M p.1 + D * M p.2 + D * M (-p.1 - p.2) := by
    let k := planeTriple p
    have hk : ∑ j, k j = 0 := hPlane p
    have hM (i : Fin 3) : 0 ≤ D * M (k i) := mul_nonneg hD (trialShearLegWeight_nonneg _)
    change ‖S k‖ ≤ D * M (k 0) + D * M (k 1) + D * M (k 2)
    rcases (hMin k).eq_or_lt with hz | hz
    · simp only [S, hZero k hk hz.symm, zero_mul, norm_zero]
      exact add_nonneg (add_nonneg (hM 0) (hM 1)) (hM 2)
    have hTri : ‖k 1‖ ≤ ‖k 0‖ + ‖k 2‖ := by
      have he : k 1 = -(k 0 + k 2) := eq_neg_iff_add_eq_zero.mpr (by
        calc
          k 1 + (k 0 + k 2) = k 0 + k 1 + k 2 := by abel
          _ = 0 := by rwa [Fin.sum_univ_three] at hk)
      rw [he, norm_neg]
      exact norm_add_le _ _
    let R := energyFactor c (k 1) / (strongEnergyFactor c (k 0) * strongEnergyFactor c (k 2))
    have hR : 0 ≤ R :=
      div_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (strongEnergyFactor_pos c (hPos k hz 0)).le
          (strongEnergyFactor_pos c (hPos k hz 2)).le)
    have hScale : ‖S k‖ ≤ C * (R / Real.sqrt (responseMinRadius k)) := by
      change ‖K k * (R : ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
      exact (mul_le_mul_of_nonneg_right (hb k hk) hR).trans_eq (by ring)
    have hRatio : R / Real.sqrt (responseMinRadius k) ≤ B * M (k 0) + B * M (k 2) := by
      by_cases h : ‖k 0‖ ≤ ‖k 2‖
      · have hRad := small_leg_product (norm_nonneg (k 0)) (norm_nonneg (k 1)) h hTri
        exact (energy_ratio_le c (hPos k hz 0) (hPos k hz 2) hz hRad).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (trialShearLegWeight_nonneg _)))
      · have hRad := small_leg_product (norm_nonneg (k 2)) (norm_nonneg (k 1)) (le_of_not_ge h)
          (by rwa [add_comm])
        have hMin' : min ‖k 2‖ (min ‖k 1‖ ‖k 0‖) = responseMinRadius k := by
          simp only [responseMinRadius, min_comm ‖k 1‖ ‖k 0‖, min_comm ‖k 1‖ ‖k 2‖, min_left_comm]
        rw [hMin'] at hRad
        have hOther := energy_ratio_le c (hPos k hz 2) (hPos k hz 0) hz hRad
        rw [mul_comm (strongEnergyFactor c (k 2))] at hOther
        exact hOther.trans
          (le_add_of_nonneg_left (mul_nonneg (by positivity) (trialShearLegWeight_nonneg _)))
    calc
      _ ≤ C * (R / Real.sqrt (responseMinRadius k)) := hScale
      _ ≤ C * (B * M (k 0) + B * M (k 2)) := mul_le_mul_of_nonneg_left hRatio hC
      _ = D * M (k 0) + D * M (k 2) := by dsimp [D]; ring
      _ ≤ _ := add_le_add (le_add_of_nonneg_right (hM 1)) le_rfl
  have hRoot : Real.sqrt (∫ k, (D * M k) ^ 2) = D * Real.sqrt (∫ k, M k ^ 2) := by
    simp_rw [mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD]
  rw [hEq]
  refine (turn_spin_bound a b d hS (trialShearLegWeight_memLp.const_mul D)
    (fun k => mul_nonneg hD (trialShearLegWeight_nonneg k)) hBound hf hg hh).trans_eq ?_
  rw [hRoot]
  unfold xNorm
  dsimp only [D]
  ring

end QG.Scalar.Laboratory
