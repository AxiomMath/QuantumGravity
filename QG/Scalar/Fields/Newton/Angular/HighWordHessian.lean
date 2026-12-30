import QG.Scalar.Fields.Newton.Angular.HighWordTerms

/-! Weak gradient and Hessian variation bounds at the word scale. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_injective
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private abbrev E := ↥freeSpace

private theorem weak_norm_pos_of_ne_zero {v : E} (hv : v ≠ 0) : 0 < weakNorm v :=
  (weakNorm_nonneg _).lt_of_ne fun h =>
    hv (weakHilbert_injective ((norm_eq_zero.mp h.symm).trans (map_zero _).symm))

private theorem weak_norm_smul_nonneg {a : ℝ} (ha : 0 ≤ a) (v : E) :
    weakNorm (a • v) = a * weakNorm v := by
  simp only [weakNorm, map_smul, norm_smul, Real.norm_of_nonneg ha]

private theorem weak_norm_inv_smul_le {v : E} {a b : ℝ} (ha : 0 < a)
    (h : weakNorm v ≤ a * b) : weakNorm (a⁻¹ • v) ≤ b := by
  rw [weak_norm_smul_nonneg (inv_nonneg.mpr ha.le)]
  exact (inv_mul_le_iff₀ ha).mpr h

/-- The chart bounds give a weak estimate for the gradient and its first
variation, and a mixed estimate for the second variation. The last input
of the second variation only costs its weak norm. -/
theorem high_word_hessian {m : ℕ} (hm : 1 ≤ m) {f : E → ℝ} (hf : NewtonKernelPair f)
    (hG : ContDiff ℝ ∞ (newtonGradient f)) {x : E} {d R C : ℝ}
    (hd : 0 < d) (hR : 1 ≤ R) (hC : 0 ≤ C) (hxw : weakNorm x ≤ 2 * d) (hx : ‖x‖ ≤ 2 * d * R ^ 2)
    (hChart : HighWordChartJets m x f d R C) :
    weakNorm (newtonGradient f x) ≤ C * d ^ 2 * R ^ 2 ∧
    (∀ v, weakNorm (fderiv ℝ (newtonGradient f) x v) ≤ C * d * R ^ 2 * weakNorm v) ∧
    ∀ u v, weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) x ![u, v]) ≤
      C * (R ^ 2 * weakNorm u + ‖u‖) * weakNorm v := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hd₂ : 0 < 2 * d := by positivity
  have hRadius : 0 < 2 * d * R ^ 2 := by positivity
  let B := C * d ^ 2 * R ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨hValue, hJet⟩ := high_directional_gradient m hf hG hd₂ hxw hx (by positivity) hChart
  have hPrice : C * d ^ 3 * R ^ 2 / (2 * d) ≤ B := by
    calc
      _ = B / 2 := by dsimp only [B]; field_simp [hd.ne']
      _ ≤ _ := div_le_self hB (by norm_num)
  refine ⟨hValue.trans hPrice, ?_, ?_⟩
  · intro v
    by_cases hv : v = 0
    · subst v
      simp [weakNorm]
    let β := weakNorm v / (2 * d)
    have hβ : 0 < β := div_pos (weak_norm_pos_of_ne_zero hv) hd₂
    let w := β⁻¹ • v
    have hw : weakNorm w ≤ 2 * d :=
      weak_norm_inv_smul_le hβ (div_mul_cancel₀ _ hd₂.ne').symm.le
    have hNormalized := hJet 1 (by omega) (fun _ => w) (fun _ => hw) 0
      (fun j hj => (hj (Fin.eq_zero j)).elim)
    rw [iteratedFDeriv_one_apply] at hNormalized
    have hvEq : β • w = v := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    calc
      _ = β * weakNorm (fderiv ℝ (newtonGradient f) x w) := by
        rw [← hvEq, map_smul, weak_norm_smul_nonneg hβ.le]
      _ ≤ β * B := mul_le_mul_of_nonneg_left (hNormalized.trans hPrice) hβ.le
      _ = (C * d * R ^ 2 * weakNorm v) / 2 := by dsimp only [β, B]; field_simp [hd.ne']
      _ ≤ _ := div_le_self (by have := weakNorm_nonneg v; positivity) (by norm_num)
  · intro u v
    let F := iteratedFDeriv ℝ 2 (newtonGradient f) x
    change weakNorm (F ![u, v]) ≤ _
    by_cases hu : u = 0
    · subst u
      rw [F.map_coord_zero (0 : Fin 2) rfl]
      simp [weakNorm]
    by_cases hv : v = 0
    · subst v
      rw [F.map_coord_zero (1 : Fin 2) rfl]
      simp [weakNorm]
    let α := max (weakNorm u / (2 * d)) (‖u‖ / (2 * d * R ^ 2))
    let β := weakNorm v / (2 * d)
    have hα : 0 < α := (div_pos (norm_pos_iff.mpr hu) hRadius).trans_le (le_max_right _ _)
    have hβ : 0 < β := div_pos (weak_norm_pos_of_ne_zero hv) hd₂
    let u' := α⁻¹ • u
    let v' := β⁻¹ • v
    have hu'w : weakNorm u' ≤ 2 * d :=
      weak_norm_inv_smul_le hα ((div_le_iff₀ hd₂).mp (le_max_left _ _))
    have hv'w : weakNorm v' ≤ 2 * d :=
      weak_norm_inv_smul_le hβ (div_mul_cancel₀ _ hd₂.ne').symm.le
    have hu's : ‖u'‖ ≤ 2 * d * R ^ 2 := by
      change ‖α⁻¹ • u‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
      exact (inv_mul_le_iff₀ hα).mpr ((div_le_iff₀ hRadius).mp (le_max_right _ _))
    have hWeak (j : Fin 2) : weakNorm ((![u', v'] : Fin 2 → E) j) ≤ 2 * d := by
      fin_cases j
      · exact hu'w
      · exact hv'w
    have hStrong (j : Fin 2) (hj : j ≠ 1) : ‖(![u', v'] : Fin 2 → E) j‖ ≤ 2 * d * R ^ 2 := by
      have h : j = 0 := by omega
      rw [h]
      exact hu's
    have hNormalized : weakNorm (F ![u', v']) ≤ B :=
      (hJet 2 (by omega) ![u', v'] hWeak 1 hStrong).trans hPrice
    have hVec : (fun j : Fin 2 => (![α, β] : Fin 2 → ℝ) j • (![u', v'] : Fin 2 → E) j) = ![u, v] := by
      funext j
      fin_cases j
      · change α • (α⁻¹ • u) = u
        rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
      · change β • (β⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    have hUnscale : F ![u, v] = (α * β) • F ![u', v'] := by
      rw [← hVec, F.map_smul_univ, Fin.prod_univ_two]
      rfl
    have hαBound : α ≤ (R ^ 2 * weakNorm u + ‖u‖) / (2 * d * R ^ 2) := by
      have hCommon : weakNorm u / (2 * d) = R ^ 2 * weakNorm u / (2 * d * R ^ 2) := by
        field_simp [hd.ne', hR₀.ne']
      dsimp only [α]
      rw [hCommon]
      exact max_le
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg u)) hRadius.le)
        (div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (weakNorm_nonneg _))) hRadius.le)
    rw [hUnscale, weak_norm_smul_nonneg (mul_nonneg hα.le hβ.le)]
    calc
      _ ≤ (α * β) * B := mul_le_mul_of_nonneg_left hNormalized (mul_nonneg hα.le hβ.le)
      _ ≤ (((R ^ 2 * weakNorm u + ‖u‖) / (2 * d * R ^ 2)) * β) * B := by gcongr
      _ = (C * (R ^ 2 * weakNorm u + ‖u‖) * weakNorm v) / 4 := by
        dsimp only [β, B]
        field_simp [hd.ne', hR₀.ne']
        ring
      _ ≤ _ := div_le_self (by have := weakNorm_nonneg u; have := weakNorm_nonneg v; positivity) (by norm_num)

end QG.Scalar.Fields
