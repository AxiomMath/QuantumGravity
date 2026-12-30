import QG.Scalar.Laboratory.Newton.Flow.NewtonJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

/-! Three scaled chart directions recover the low-order weak derivative bounds. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private abbrev E := ↥freeSpace
private abbrev Chart := ℝ × (Fin 3 → ℝ)

/-- Up to order three, each weak unit direction can be represented by a
separate chart column scaled by `u^5`. The jet bound leaves a factor of `u`
after all column scales are removed. -/
theorem high_angular_chart {x : E} {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {u C : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hC : 0 ≤ C)
    (hChart : ∀ T : (ℝ × (Fin 3 → ℝ)) →L[ℝ] E, T (1, 0) = x →
      (∀ z, ‖z‖ ≤ 12 → weakNorm (T z - z.1 • x) ≤ 36 * u ^ 5) →
      NewtonJets 3 (1, 0) (f ∘ T) (C * u ^ 16)) :
    ∀ i ≤ 3, ∀ v : Fin i → E, (∀ j, weakNorm (v j) ≤ 1) →
      |iteratedFDeriv ℝ i f x v| ≤ C * u := by
  intro i hi v hv
  let δ := u ^ 5
  have hδ : 0 < δ := pow_pos hu _
  let e := Fin.castLEEmb hi
  let D : (Fin 3 → ℝ) →L[ℝ] E :=
    ∑ j : Fin i, (ContinuousLinearMap.proj (e j)).smulRight (δ • v j)
  let T : Chart →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).smulRight x +
      D.comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  have hT (z : Chart) : T z = z.1 • x + ∑ j : Fin i, z.2 (e j) • (δ • v j) := by
    simp [T, D, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hAt : T (1, 0) = x := by rw [hT]; simp
  have hWeak (z : Chart) (hz : ‖z‖ ≤ 12) : weakNorm (T z - z.1 • x) ≤ 36 * u ^ 5 := by
    rw [hT, add_sub_cancel_left, weakNorm, map_sum]
    have hCoordinate (j : Fin i) : ‖z.2 (e j)‖ ≤ 12 :=
      (norm_le_pi_norm z.2 (e j)).trans ((norm_snd_le z).trans hz)
    have hColumn (j : Fin i) : ‖weakHilbert (z.2 (e j) • (δ • v j))‖ ≤ 12 * δ := by
      rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hδ.le]
      have hv' : ‖weakHilbert (v j)‖ ≤ 1 := hv j
      exact mul_le_mul (hCoordinate j) (mul_le_of_le_one_right hδ.le hv')
        (mul_nonneg hδ.le (norm_nonneg _)) (by norm_num)
    calc
      _ ≤ ∑ j : Fin i, ‖weakHilbert (z.2 (e j) • (δ • v j))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin i, 12 * δ := Finset.sum_le_sum fun j _ => hColumn j
      _ = (i : ℝ) * (12 * δ) := by simp
      _ ≤ 36 * u ^ 5 := by
        have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
        calc
          _ ≤ 3 * (12 * δ) := mul_le_mul_of_nonneg_right hi' (by positivity)
          _ = _ := by dsimp only [δ]; ring
  let w (j : Fin i) : Chart := (0, Pi.single (e j) 1)
  have hw (j : Fin i) : ‖w j‖ ≤ 1 := by
    change ‖((0 : ℝ), (Pi.single (e j) 1 : Fin 3 → ℝ))‖ ≤ 1
    rw [Prod.norm_def, max_le_iff]
    refine ⟨by simp, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_⟩
    by_cases h : l = e j
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  have hDirection (j : Fin i) : T (w j) = δ • v j := by
    rw [hT]
    simp only [w, zero_smul, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [Pi.single_eq_of_ne (e.injective.ne hlj)]
    · simp
  have hJets := hChart T hAt hWeak
  have hBound : ‖iteratedFDeriv ℝ i (f ∘ T) (1, 0) w‖ ≤ C * u ^ 16 := by
    simpa only [Finset.prod_const_one, mul_one] using
      ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
        (b := fun _ => 1) (hJets.bound i hi) hw
  have hPull : iteratedFDeriv ℝ i (f ∘ T) (1, 0) w =
      δ ^ i • iteratedFDeriv ℝ i f x v := by
    rw [T.iteratedFDeriv_comp_right hf (1, 0) (by simp), hAt,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp_rw [hDirection]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ i f x).map_smul_univ (fun _ => δ) v
  rw [hPull, norm_smul, Real.norm_of_nonneg (pow_nonneg hδ.le _), Real.norm_eq_abs] at hBound
  have hPow : u ^ 16 ≤ δ ^ i * u := by
    dsimp only [δ]
    rw [← pow_mul, ← pow_succ]
    exact pow_le_pow_of_le_one hu.le hu₁ (by omega)
  apply le_of_mul_le_mul_left _ (pow_pos hδ i)
  calc
    _ ≤ C * u ^ 16 := hBound
    _ ≤ C * (δ ^ i * u) := mul_le_mul_of_nonneg_left hPow hC
    _ = _ := by ring

end QG.Scalar.Fields
