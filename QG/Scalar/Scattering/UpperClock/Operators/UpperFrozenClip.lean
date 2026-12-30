import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenSupport
import QG.Scalar.Scattering.Radial.RadialClip

/-! Comparison of frozen and physical occupation weights at bounded energy. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

open private upperFrozenObservable frozenSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenProjection

variable {c : Constants} {x : Realized c}

/-- The frozen clipped weight multiplies each wave by the symbol at its frozen count. -/
theorem upperFrozenClip_wave (x : Realized c) (u : ℝ) (K L r n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (radialClip (upperFrozenSpectral x u) K L r v) k =
      radialClipSymbol K L r (upperFrozenCount c u (c.hbar • k)) • x.F.wave n v k :=
  (upperFrozenObservable c u).spectral_bounded (frozenSectors x) (radialClipSymbol_bb K L r) n v

private theorem norm_le_of_wave_norm_le (x : Realized c) {v w : x.H.E} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ n (i : Spins n), ∀ᵐ k ∂volume, ‖x.F.wave n v k i‖ ≤ D * ‖x.F.wave n w k i‖) :
    ‖v‖ ≤ D * ‖w‖ := by
  let S := frozenSectors x
  have hv := S.coordinate_sum v
  have hw := (S.coordinate_sum w).mul_left (D^2)
  have hle (i : Boson.WaveIndex) : ‖S.coordinate i v‖^2 ≤ D^2 * ‖S.coordinate i w‖^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [S.coordinate_ae i v, S.coordinate_ae i w, h i.1 i.2] with k hkv hkw hk
    rw [hkv, hkw]
    exact hk
  have hsq := hv.summable.tsum_le_tsum hle hw.summable
  rw [hv.tsum_eq, hw.tsum_eq, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mp hsq

private theorem radialClipSymbol_number_le (K L r n f : ℕ) (hn : n ≤ f + K) :
    ‖radialClipSymbol 0 L r n‖ ≤ (2 : ℝ)^r * ‖radialClipSymbol K L r f‖ := by
  have hbase : 1 + min L n ≤ 2 * (1 + max K (min L f)) := by omega
  have hreal : ((1 + min L n : ℕ) : ℝ) ≤ 2 * ((1 + max K (min L f) : ℕ) : ℝ) := by
    exact_mod_cast hbase
  rw [radialClipSymbol_norm, radialClipSymbol_norm, zero_max, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hreal r

private theorem radialClipSymbol_frozen_le {u : ℝ} (hu : 1 ≤ u) (L r n f : ℕ) (hf : f ≤ n) :
    ‖radialClipSymbol ⌈(1+u)^66⌉₊ L r f‖ ≤
      ‖radialClipSymbol 0 L r n‖ + (3 : ℝ)^r * (1+u)^(66*r) := by
  let K := ⌈(1+u)^66⌉₊
  have ha : 1 ≤ 1+u := by linarith
  have ha₆₆ : 1 ≤ (1+u)^66 := one_le_pow₀ ha
  have hK : ((1 + K : ℕ) : ℝ) ≤ 3 * (1+u)^66 := by
    have hceil : (K : ℝ) < (1+u)^66 + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith
  have hP := pow_le_pow_left₀ (Nat.cast_nonneg _) hK r
  rw [mul_pow, ← pow_mul] at hP
  rw [radialClipSymbol_norm, radialClipSymbol_norm, zero_max]
  change ((1 + max K (min L f) : ℕ) : ℝ)^r ≤
    ((1 + min L n : ℕ) : ℝ)^r + (3 : ℝ)^r * (1+u)^(66*r)
  by_cases hk : K ≤ min L f
  · rw [max_eq_right hk]
    have hbase : ((1 + min L f : ℕ) : ℝ) ≤ ((1 + min L n : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (min_le_min_left L hf) 1
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase r).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [max_eq_left (le_of_not_ge hk)]
    exact hP.trans (le_add_of_nonneg_left (by positivity))

theorem upperFrozenClip_number_le {u : ℝ} (hu : 1 ≤ u) (L r : ℕ) {v : x.H.E}
    (hv : boundedEnergy x (c.mass * u) v) :
    ‖radialClip (radialNumber x) 0 L r v‖ ≤
      (2 : ℝ)^r * ‖radialClip (upperFrozenSpectral x u) ⌈(1+u)^66⌉₊ L r v‖ := by
  let K := ⌈(1+u)^66⌉₊
  apply norm_le_of_wave_norm_le x (by positivity)
  intro n i
  filter_upwards [radialClip_wave x 0 L r n v, upperFrozenClip_wave x u K L r n v,
    upperFrozenCount_sector_le_add_of_boundedEnergy hu hv n] with k hN hF hbound
  rw [hN, hF]
  change ‖radialClipSymbol 0 L r n * x.F.wave n v k i‖ ≤
    (2 : ℝ)^r * ‖radialClipSymbol K L r (upperFrozenCount c u (c.hbar • k)) * x.F.wave n v k i‖
  by_cases hz : x.F.wave n v k = 0
  · simp [hz]
  · rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (radialClipSymbol_number_le K L r n _ (hbound hz)) (norm_nonneg _)

theorem upperFrozenClip_le_number_add {u : ℝ} (hu : 1 ≤ u) (L r : ℕ) (v : x.H.E) :
    ‖radialClip (upperFrozenSpectral x u) ⌈(1+u)^66⌉₊ L r v‖ ≤
      ‖radialClip (radialNumber x) 0 L r v‖ + (3 : ℝ)^r * (1+u)^(66*r) * ‖v‖ := by
  let K := ⌈(1+u)^66⌉₊
  let D : ℝ := (3 : ℝ)^r * (1+u)^(66*r)
  let N := radialClip (radialNumber x) 0 L r
  let F := radialClip (upperFrozenSpectral x u) K L r
  let S := frozenSectors x
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcmp : ‖F v‖ ≤ 1 * ‖N v + (D : ℂ) • v‖ := by
    apply norm_le_of_wave_norm_le x zero_le_one
    intro n i
    have hadd : x.F.wave n (N v + (D : ℂ) • v) =ᵐ[volume]
        x.F.wave n (N v) + x.F.wave n ((D : ℂ) • v) := S.wave_add n _ _
    have hsmul : x.F.wave n ((D : ℂ) • v) =ᵐ[volume] (D : ℂ) • x.F.wave n v :=
      S.wave_smul n _ _
    filter_upwards [radialClip_wave x 0 L r n v, upperFrozenClip_wave x u K L r n v,
      hadd, hsmul] with k hN hF ha hs
    rw [hF, ha, one_mul]
    change ‖radialClipSymbol K L r (upperFrozenCount c u (c.hbar • k)) * x.F.wave n v k i‖ ≤
      ‖x.F.wave n (N v) k i + x.F.wave n ((D : ℂ) • v) k i‖
    rw [hN, hs]
    change ‖radialClipSymbol K L r (upperFrozenCount c u (c.hbar • k)) * x.F.wave n v k i‖ ≤
      ‖radialClipSymbol 0 L r n * x.F.wave n v k i + (D : ℂ) * x.F.wave n v k i‖
    have hsym : radialClipSymbol 0 L r n = (‖radialClipSymbol 0 L r n‖ : ℂ) := by
      rw [radialClipSymbol_norm, radialClipSymbol, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hnorm : ‖radialClipSymbol 0 L r n + (D : ℂ)‖ = ‖radialClipSymbol 0 L r n‖ + D := by
      conv_lhs => rw [hsym, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hD)]
    have hcount : upperFrozenCount c u (c.hbar • k) ≤ n := by
      unfold upperFrozenCount
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))
    rw [← add_mul, norm_mul, norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_right (radialClipSymbol_frozen_le hu L r n _ hcount) (norm_nonneg _)
  rw [one_mul] at hcmp
  refine hcmp.trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hD]

theorem upperFrozenClip_propagate {u : ℝ} (hu : 1 ≤ u) (L r : ℕ) {C : ℝ} (hC : 0 ≤ C)
    {v w : x.H.E} (_hv : boundedEnergy x (c.mass * u) v) (hw : boundedEnergy x (c.mass * u) w)
    (h : ‖radialClip (upperFrozenSpectral x u) ⌈(1+u)^66⌉₊ L r w‖ ≤
      C * ‖radialClip (upperFrozenSpectral x u) ⌈(1+u)^66⌉₊ L r v‖) :
    ‖radialClip (radialNumber x) 0 L r w‖ ≤
      ((6 : ℝ)^r * C) * (‖radialClip (radialNumber x) 0 L r v‖ + (1+u)^(66*r) * ‖v‖) := by
  let F := radialClip (upperFrozenSpectral x u) ⌈(1+u)^66⌉₊ L r
  let N := radialClip (radialNumber x) 0 L r
  have h₃ : 1 ≤ (3 : ℝ)^r := one_le_pow₀ (by norm_num)
  calc
    ‖N w‖ ≤ (2 : ℝ)^r * ‖F w‖ := upperFrozenClip_number_le hu L r hw
    _ ≤ (2 : ℝ)^r * (C * ‖F v‖) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (2 : ℝ)^r * (C * (‖N v‖ + (3 : ℝ)^r * (1+u)^(66*r) * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (upperFrozenClip_le_number_add hu L r v) hC)
        (by positivity)
    _ ≤ (2 : ℝ)^r * (C * ((3 : ℝ)^r * (‖N v‖ + (1+u)^(66*r) * ‖v‖))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hC
      rw [mul_add, mul_assoc ((3 : ℝ)^r)]
      exact add_le_add (le_mul_of_one_le_left (norm_nonneg (N v)) h₃) le_rfl
    _ = _ := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
      ring

end QG.Scalar.Scattering
