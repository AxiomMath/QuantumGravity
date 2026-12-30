import QG.Scalar.Scattering.PairComparison.PairGenerator
import QG.Scalar.Scattering.Collision.Occupation.PairSmallLog

/-! Small-energy Schur bounds for both actual pair prescriptions, with
the logarithmic factor uniform over all invariant masses in the band. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem pair_lab_log_le {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    1 + Real.log (2 / (B * D)^2) ≤ (3 + |Real.log (2 / B^2)|) * (1 + |Real.log D|) := by
  have he : (2 / (B * D)^2 : ℝ) = (2 / B^2) / D^2 := by
    field_simp
  rw [he, Real.log_div (by positivity) (by positivity), Real.log_pow]
  have h := abs_nonneg (Real.log (2 / B^2))
  have h' := abs_nonneg (Real.log D)
  nlinarith [le_abs_self (Real.log (2 / B^2)), neg_le_abs (Real.log D), mul_nonneg h h']

private theorem invariantMass_le_lab_energy {P : Four} (hP : P ∈ futureCone) :
    invariantMass P ≤ P.1 := by
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  apply (sq_le_sq₀ (invariantMass_pos_of_future P hP).le hE.le).mp
  rw [invariantMass_sq_of_future P hP]
  exact sub_le_self _ (sq_nonneg _)

private theorem pair_lab_power_log_bound {B D E m : ℝ} (hB : 0 < B) (hm : 0 < m)
    (hmE : m ≤ E) (hED : E ≤ D) (hBD : B * D ≤ 1) :
    let t := (B * m)^2
    let L : ℝ := 2^6 * (Nat.factorial 6 : ℝ) * Real.sqrt (2 * Real.exp 1)
    let U := 3 + |Real.log (2 / B^2)|
    t * (1 + Real.log (2/t))^6 ≤ (L * B^2 * U^6 * (D * (1 + |Real.log D|)^6)) * E := by
  intro t L U
  let r := B * m
  let s := B * D
  have hr : 0 < r := mul_pos hB hm
  have hD : 0 < D := hm.trans_le (hmE.trans hED)
  have hrs : r ≤ s := mul_le_mul_of_nonneg_left (hmE.trans hED) hB.le
  have hlog := pair_log_at_smaller_scale hr hrs hBD 6
  have hs : 0 < s := mul_pos hB hD
  have hs₂ : s^2 ≤ (2 : ℝ) := (pow_le_one₀ hs.le hBD).trans (by norm_num)
  have hJs : 0 ≤ 1 + Real.log (2 / s^2) :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_div (pow_pos hs 2)).mpr hs₂))
  have hr₂ : r^2 ≤ (2 : ℝ) := (pow_le_one₀ hr.le (hrs.trans hBD)).trans (by norm_num)
  have hJr : 0 ≤ 1 + Real.log (2 / r^2) :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_div (pow_pos hr 2)).mpr hr₂))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hBE : 0 ≤ B * E := mul_nonneg hB.le (hm.le.trans hmE)
  have hmajor : (1 + Real.log (2 / s^2))^6 ≤ (U * (1 + |Real.log D|))^6 :=
    pow_le_pow_left₀ hJs (pair_lab_log_le hB hD) _
  calc
    t * (1 + Real.log (2/t))^6 = r * (r * (1 + Real.log (2/r^2))^6) := by
      change r^2 * _ = _
      ring
    _ ≤ (B * E) * (L * s * (1 + Real.log (2 / s^2))^6) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmE hB.le) hlog (mul_nonneg hr.le (pow_nonneg hJr _))
        hBE
    _ ≤ (B * E) * (L * s * (U * (1 + |Real.log D|))^6) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmajor (mul_nonneg hL hs.le)) hBE
    _ = _ := by dsimp only [s]; ring

set_option maxHeartbeats 400000 in
/-- Below one common lab-energy threshold, both absolute, energy-normalized
pair Schur integrals are uniformly bounded by `K D (1 + |log D|)^6`. -/
theorem exists_pair_energy_normalized_small_schur (A : CollisionData) (c : Constants) :
    ∃ d > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ D ∈ Ioc (0 : ℝ) d,
      ∀ (adjusted : Bool) (i j : Spins 2) (P : Four), P ∈ futureCone → P.1 ≤ D → ∀ a : Angle,
        let M := pairEnergyNormalizedKernel (pairKernel A c adjusted)
        let S := K * (D * (1 + |Real.log D|)^6)
        (∫⁻ b, ‖M (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal S ∧
        (∫⁻ b, ‖M (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal S := by
  obtain ⟨C, hC, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  obtain ⟨e, he, N, hN, hns⟩ := pairKernel_nonscalar_schur_small A c hC
  obtain ⟨T, hT, hs⟩ := scalar_pairKernel_fibre_rows_small A c
  let ε := min e (min 1 (A.edge / 2))
  have hε : 0 < ε := lt_min he.1 (lt_min one_pos (half_pos A.small.2.1))
  let B := Real.sqrt (c.G / c.hbar)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos c.gravity c.quantum)
  let d := Real.sqrt ε / B
  have hd : 0 < d := div_pos (Real.sqrt_pos.mpr hε) hB
  let W := max N T
  have hW : 0 ≤ W := hN.trans (le_max_left _ _)
  let L : ℝ := 2^6 * (Nat.factorial 6 : ℝ) * Real.sqrt (2 * Real.exp 1)
  let U := 3 + |Real.log (2 / B^2)|
  let K := W * (L * B^2 * U^6)
  refine ⟨d, hd, K, by dsimp only [K, L, U]; positivity, ?_⟩
  intro D hD adjusted i j P hP hED a M S
  let m := invariantMass P
  let t := c.G * m^2 / c.hbar
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have ht : 0 < t := by dsimp only [t]; positivity [c.gravity, c.quantum]
  have htEq : t = (B * m)^2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg c.gravity.le c.quantum.le)]
    dsimp only [t]
    ring
  have hBD : B * D ≤ Real.sqrt ε := by
    have h := (le_div_iff₀ hB).mp hD.2
    exact (mul_comm B D).le.trans h
  have hBD₁ : B * D ≤ 1 := hBD.trans (Real.sqrt_le_one.mpr
    ((min_le_left _ _ : ε ≤ e).trans he.2))
  have hte : t ≤ ε := by
    rw [htEq, ← Real.sq_sqrt hε.le]
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
      ((invariantMass_le_lab_energy hP).trans hED) hB.le).trans hBD) _
  let p := boostedRestPair P
  let ℓ := t * (1 + Real.log (2/t))^6
  have hℓ : 0 ≤ ℓ := by dsimp only [ℓ]; positivity
  have hrow :
      (∫⁻ b, ‖pairKernel A c adjusted (p a) (p b) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (W * ℓ) ∧
      (∫⁻ b, ‖pairKernel A c adjusted (p b) (p a) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (W * ℓ) := by
    by_cases hall : allScalar i ∧ allScalar j
    · have hb := hs P hP ⟨ht, hte.trans (min_le_right _ _)⟩ adjusted i j hall.1 hall.2 a
      have hle : ENNReal.ofReal (T * t * (1 + Real.log (2/t))^6) ≤ ENNReal.ofReal (W * ℓ) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ
      exact ⟨hb.1.trans hle, hb.2.trans hle⟩
    · have hb := hns P hP (htree P hP) (hte.trans (min_le_left _ _)) adjusted i j hall a
      have hle := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left N T) hℓ)
      exact ⟨hb.1.trans hle, hb.2.trans hle⟩
  have hℓE : ℓ ≤ (L * B^2 * U^6 * (D * (1 + |Real.log D|)^6)) * P.1 := by
    dsimp only [ℓ]
    rw [htEq]
    exact pair_lab_power_log_bound hB hm (invariantMass_le_lab_energy hP) hED hBD₁
  have hp (b : Angle) : total (p b) = P := total_boostedRestPair P hP b
  have hpmeas : Measurable p := by
    simpa only [Function.comp_def, p] using
      measurable_boostedRestPair.comp (measurable_prodMk_left (x := P))
  have hmeas := measurable_pairKernel A c adjusted i j
  have hr : Measurable (fun b => pairKernel A c adjusted (p a) (p b) i j) := by
    have h := (hmeas.comp (measurable_prodMk_left (x := p a))).comp hpmeas
    simpa only [Function.comp_def] using h
  have hc : Measurable (fun b => pairKernel A c adjusted (p b) (p a) i j) := by
    have h := (hmeas.comp (measurable_prodMk_right (y := p a))).comp hpmeas
    simpa only [Function.comp_def] using h
  have hS : S = W * (L * B^2 * U^6 * (D * (1 + |Real.log D|)^6)) := by dsimp only [S, K]; ring
  constructor
  · change (∫⁻ b, ‖pairKernel A c adjusted (p a) (p b) i j / ((total (p a)).1 : ℂ)‖ₑ ∂phaseTwo) ≤ _
    simp only [hp a, hS]
    exact lintegral_enorm_div_energy_le
      (F := fun b => pairKernel A c adjusted (p a) (p b) i j) hr hE hW hℓE hrow.1
  · change (∫⁻ b, ‖pairKernel A c adjusted (p b) (p a) i j / ((total (p b)).1 : ℂ)‖ₑ ∂phaseTwo) ≤ _
    simp only [hp, hS]
    exact lintegral_enorm_div_energy_le
      (F := fun b => pairKernel A c adjusted (p b) (p a) i j) hc hE hW hℓE hrow.2

end QG.Scalar.Scattering
