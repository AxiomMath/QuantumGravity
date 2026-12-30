import QG.Scalar.Measurements.Stations.Rays.StationRaySquare
import QG.Scalar.Measurements.Stations.Rays.StationCapSum

/-! A smooth primitive for the first-order radial operator on compact test data. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationRayPrimitive {d : ℝ} (hd : 0 < d) (n : ℕ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo 0 d) :
    ∃ W : ℝ → ℝ, ContDiff ℝ ∞ W ∧ (∃ δ > (0:ℝ), ∀ r < δ, W r = 0) ∧
      (∀ r ∈ Ioo 0 d, deriv W r + (n:ℝ)*(W r/r) = g r) ∧
      stationCapMode d n W ≤ ∫ r in (0:ℝ)..d, (g r)^2 := by
  let f (r : ℝ) := r^n * g r
  let F (s : ℝ) := ∫ r in (0:ℝ)..s, f r
  let W (s : ℝ) := F s / s^n
  have hf : ContDiff ℝ ∞ f := (contDiff_id.pow n).mul hg
  have hFD (s : ℝ) : HasDerivAt F (f s) s :=
    (hf.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun s => (hFD s).differentiableAt, ?_⟩
    rw [show deriv F = f from funext fun s => (hFD s).deriv]
    exact hf
  have hOrigin : (0:ℝ) ∈ (tsupport g)ᶜ := fun h => (hs h).1.false
  obtain ⟨l, δ, hδ, hNear⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isClosed_tsupport g).isOpen_compl.mem_nhds hOrigin)
  have hgZero (r : ℝ) (hr : r < δ) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hNear ⟨hδ.1.trans (hs h).1, hr⟩ h
  have hWZero (s : ℝ) (hsδ : s < δ) : W s = 0 := by
    have hFZero : F s = 0 := by
      calc
        F s = ∫ r in (0:ℝ)..s, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro r hr
          simp only [f, hgZero r (hr.2.trans_lt (max_lt hδ.2 hsδ)), mul_zero]
        _ = 0 := by simp
    simp only [W, hFZero, zero_div]
  have hW : ContDiff ℝ ∞ W := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    by_cases hs₀ : s = 0
    · subst s
      have hNearZero : ∀ᶠ r : ℝ in 𝓝 0, r < δ := Iio_mem_nhds hδ.2
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (hNearZero.mono fun r hr => hWZero r hr)
    · exact hF.contDiffAt.div (contDiff_id.pow n).contDiffAt (pow_ne_zero n hs₀)
  have hLaw (r : ℝ) (hr : r ∈ Ioo 0 d) : deriv W r + (n:ℝ)*(W r/r) = g r := by
    have hr₀ := hr.1.ne'
    have hCoeff : (n:ℝ)*r^(n-1) = (n:ℝ)*r^n/r := by
      cases n with
      | zero => simp
      | succ m => rw [Nat.succ_sub_one, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr₀]
    have hPow : HasDerivAt (fun s => s^n) ((n:ℝ)*r^n/r) r := by
      simpa only [mul_one, hCoeff] using (hasDerivAt_id' r).fun_pow n
    have hDeriv := ((hFD r).fun_div hPow (pow_ne_zero n hr₀)).deriv
    change deriv W r = _ at hDeriv
    rw [hDeriv]
    dsimp only [W, f]
    field_simp [hr₀]
    ring
  have hInt : (∫ r in (0:ℝ)..d, (deriv W r + (n:ℝ)*(W r/r))^2) =
      ∫ r in (0:ℝ)..d, (g r)^2 :=
    intervalIntegral.integral_congr_Ioo_of_le hd.le fun r hr => by rw [hLaw r hr]
  have hSquare :=
    (stationRaySquare hd n (fun s _ => (hW.of_le (by simp)).contDiffAt) (hWZero 0 hδ.2)).2
  refine ⟨W, hW, ⟨δ, hδ.2, hWZero⟩, hLaw, ?_⟩
  rw [← hInt, hSquare]
  exact le_add_of_nonneg_right (by positivity)

end QG.Scalar.Measurements.Stations
