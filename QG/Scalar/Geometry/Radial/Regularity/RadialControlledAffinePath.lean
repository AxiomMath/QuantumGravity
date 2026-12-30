import QG.Scalar.Geometry.Radial.Regularity.RadialHighAffinePath
import QG.Scalar.Geometry.Radial.Regularity.RadialControlledPhaseLimit

/-! The signed uncut path with only order-six and higher generator estimates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

open private radial_toEnergy_toAmp radial_toAmp_toEnergy radial_high_inv_tendsto_zero from QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit
open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification

set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Pass from smooth upper-frequency approximations of the actual selected
generator to the all-order signed phase path for an original annular input.
The higher a priori bounds and consistency of the regularized generator
are used on a buffered interval. -/
theorem radial_smooth_path_of_high_order_regularized_affine_generator
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H)
    {L : ℝ → Amp → Amp} (B : ℕ → ℝ → Phase →L[ℝ] Phase)
    (hL : ∀ s ∈ Icc (-H) H, ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      (∀ m, 6 ≤ m → B m s (coordinates (m+1) y) = coordinates m (L s y)) ∧
      RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y)))
    (hB : ∀ m, 6 ≤ m → ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-H) H, ‖B m s‖ ≤ C)
    {x : Amp} (hx : SmoothEnergy (toEnergy units x)) (u : ℕ → ℝ → Amp) (V : ℕ → ℕ → ℝ → Phase)
    (hStart : ∃ C ≥ (0 : ℝ), ∀ n, xNorm 6 (u n 0 - toEnergy units x) ≤ C * (2*((n : ℝ)+1)⁻¹))
    (hu : ∀ n s, SmoothEnergy (u n s))
    (hEq : ∀ n s, s ∈ Icc (-H) H → ∀ m, 6 ≤ m →
      HasDerivAt (fun r => coordinates m (u n r)) (V n m s) s)
    {K : ℕ → ℝ}
    (hBound : ∀ m, 6 ≤ m → ∀ n s, s ∈ Icc (-H) H → xNorm m (u n s) ≤ K m)
    (hDefect : ∀ m, 6 ≤ m → ∃ K ≥ (0 : ℝ), ∀ n s, s ∈ Icc (-H) H →
      ‖V n m s - coordinates m (L s (u n s))‖ ≤ (2*((n : ℝ)+1)⁻¹) * K) :
    ∃ w : ℝ → Amp, w 0 =ᵐ[volume] x ∧
      (∀ s ∈ Icc (-H) H, SmoothEnergy (toEnergy units (w s)) ∧
        ∀ m, xNorm m (toEnergy units (w s)) ≤ K (max m 6)) ∧
      ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧
        (∀ m, HasDerivAt (fun r => coordinates m (toEnergy units (w r)))
          (coordinates m (L s (toEnergy units (w s)))) s) ∧
        RadialAffinePhaseRate A (d+s) (toEnergy units (w s))
          (coordinates 6 (L s (toEnergy units (w s)))) := by
  let y := toEnergy units x
  have hy : SmoothEnergy y := hx
  obtain ⟨C₀,hC₀,hStart⟩ := hStart
  obtain ⟨C₁,hC₁,hDefect₆⟩ := hDefect 6 le_rfl
  obtain ⟨C₂,hC₂,hCauchy⟩ := radial_affine_phase_cauchy_of_defects A d H (B 6)
    (fun s hs z hz => ⟨(hL s hs z hz).1,(hL s hs z hz).2.1 6 le_rfl,(hL s hs z hz).2.2⟩)
    hC₀ hC₁ hy u (fun n => V n 6) hStart hu (fun n s hs => hEq n s hs 6 le_rfl) hDefect₆
  have hLimitStart : Tendsto (fun n => coordinates 2 (u n 0)) atTop (𝓝 (coordinates 2 y)) := by
    have h₀ : Tendsto (fun n : ℕ => C₀ * (2*((n : ℝ)+1)⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using radial_high_inv_tendsto_zero.const_mul C₀
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
      (Eventually.of_forall fun _ => dist_nonneg)
    exact Eventually.of_forall fun n => by
      rw [dist_eq_norm,← coordinates_sub (hu n 0 2) (hy 2)]
      exact (coordinates_norm_le_xNorm (x_sub (hu n 0 2) (hy 2))).trans
        (((lower_X (show 2 ≤ 6 by decide) (x_sub (hu n 0 6) (hy 6))).2).trans (hStart n))
  have hDefectLimit (m : ℕ) (hm : 6 ≤ m) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-H) H, ‖V n m s - coordinates m (L s (u n s))‖ < ε := by
    obtain ⟨K, _, hK⟩ := hDefect m hm
    have h₀ : Tendsto (fun n : ℕ => (2*((n : ℝ)+1)⁻¹) * K) atTop (𝓝 0) := by
      simpa only [zero_mul] using radial_high_inv_tendsto_zero.mul_const K
    exact (h₀.eventually (gt_mem_nhds hε)).mono fun n hn s hs => (hK n s hs).trans_lt hn
  have hPhysical (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ j ≥ N, ∀ s ∈ Icc (-H) H,
      normAmp (u n s - u j s) ≤ ε := by
    have h₀ : Tendsto (fun n : ℕ => C₂ * (2*((n : ℝ)+1)⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using radial_high_inv_tendsto_zero.const_mul C₂
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h₀.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨N,fun n hn j hj s hs => (hCauchy n j s hs).trans (by
      rw [mul_add]
      linarith only [hN n hn,hN j hj])⟩
  have hAll (m : ℕ) : ∃ M : ℝ, ∀ n s, s ∈ Icc (-H) H → xNorm m (u n s) ≤ M := by
    refine ⟨K (max m 6),fun n s hs => ?_⟩
    exact ((lower_X (le_max_left m 6) (hu n s (max m 6))).2).trans
      (hBound _ (le_max_right m 6) n s hs)
  obtain ⟨f,hf₀,hSmooth,hConv,hDeriv⟩ := radial_phase_limit_of_high_order_vanishing_defect B hT hTH
    (fun s hs z hz => ⟨(hL s hs z hz).1,(hL s hs z hz).2.1⟩)
    hB hy u hLimitStart V (fun n s _ => hu n s) hEq hDefectLimit hAll hPhysical
  have hFBound (s : ℝ) (hs : s ∈ Icc (-H) H) (m : ℕ) :
      xNorm m (f s) ≤ K (max m 6) := by
    refine xNorm_le_of_coordinates_tendsto (fun n => hu n s m) (hSmooth s hs m) ?_
      ((hConv m).tendsto_at hs)
    intro n
    exact ((lower_X (le_max_left m 6) (hu n s (max m 6))).2).trans
      (hBound _ (le_max_right m 6) n s hs)
  let w := toAmp units ∘ f
  have hA (s : ℝ) : toEnergy units (w s) =ᵐ[volume] f s := radial_toEnergy_toAmp _
  have hw₀' : w 0 =ᵐ[volume] toAmp units (toEnergy units x) := by
    filter_upwards [hf₀] with k hk
    simp only [w,Function.comp_apply,toAmp,weightedAmp,y,hk]
  have hw₀ := hw₀'.trans (radial_toAmp_toEnergy x)
  have hwSmooth (s : ℝ) (hs : s ∈ Icc (-H) H) : SmoothEnergy (toEnergy units (w s)) :=
    fun m => x_of_ae (hSmooth s hs m) (hA s).symm
  refine ⟨w,hw₀,fun s hs => ⟨hwSmooth s hs, fun m => ?_⟩,
    fun s hs => ?_⟩
  · rw [QG.Scalar.Geometry.xNorm_eq_of_ae _ (hA s)]
    exact hFBound s hs m
  · have hsI : s ∈ Ioo (-H) H := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hsS := Ioo_subset_Icc_self hsI
    have hfRate := hL s hsS _ (hSmooth s hsS)
    have hwRate := hL s hsS _ (hwSmooth s hsS)
    have hRate₆ : coordinates 6 (L s (toEnergy units (w s))) =
        coordinates 6 (L s (f s)) := by
      rw [← hwRate.2.1 6 le_rfl, ← hfRate.2.1 6 le_rfl,
        SmallBranch.coordinates_congr (hwSmooth s hsS 7) (hSmooth s hsS 7) (hA s)]
    have hRateEq := SmallBranch.ae_eq_of_coordinates_eq (hwRate.1 6) (hfRate.1 6) hRate₆
    refine ⟨hwSmooth s hsS,fun m => ?_,hwRate.2.2⟩
    rw [SmallBranch.coordinates_congr (hwRate.1 m) (hfRate.1 m) hRateEq]
    apply (hDeriv s hs m).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hsI] with r hr
    have hrS := Ioo_subset_Icc_self hr
    exact SmallBranch.coordinates_congr (hwSmooth r hrS m) (hSmooth r hrS m) (hA r)

theorem radial_signed_path_of_high_order_regularized_affine_generator
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H)
    {L : ℝ → Amp → Amp} (B : ℕ → ℝ → Phase →L[ℝ] Phase)
    (hL : ∀ s ∈ Icc (-H) H, ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      (∀ m, 6 ≤ m → B m s (coordinates (m+1) y) = coordinates m (L s y)) ∧
      RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y)))
    (hB : ∀ m, 6 ≤ m → ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-H) H, ‖B m s‖ ≤ C)
    {x : Amp} (hx : Annular x) (u : ℕ → ℝ → Amp) (V : ℕ → ℕ → ℝ → Phase)
    (hStart : ∃ C ≥ (0 : ℝ), ∀ n, xNorm 6 (u n 0 - toEnergy units x) ≤ C * (2*((n : ℝ)+1)⁻¹))
    (hu : ∀ n s, SmoothEnergy (u n s))
    (hEq : ∀ n s, s ∈ Icc (-H) H → ∀ m, 6 ≤ m →
      HasDerivAt (fun r => coordinates m (u n r)) (V n m s) s)
    {K : ℕ → ℝ}
    (hBound : ∀ m, 6 ≤ m → ∀ n s, s ∈ Icc (-H) H → xNorm m (u n s) ≤ K m)
    (hDefect : ∀ m, 6 ≤ m → ∃ K ≥ (0 : ℝ), ∀ n s, s ∈ Icc (-H) H →
      ‖V n m s - coordinates m (L s (u n s))‖ ≤ (2*((n : ℝ)+1)⁻¹) * K) :
    ∃ w : ℝ → Amp, w 0 =ᵐ[volume] x ∧
      (∀ s ∈ Icc (-H) H, SmoothEnergy (toEnergy units (w s)) ∧
        ∀ m, xNorm m (toEnergy units (w s)) ≤ K (max m 6)) ∧
      ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧
        (∀ m, HasDerivAt (fun r => coordinates m (toEnergy units (w r)))
          (coordinates m (L s (toEnergy units (w s)))) s) ∧
        RadialAffinePhaseRate A (d+s) (toEnergy units (w s))
          (coordinates 6 (L s (toEnergy units (w s)))) := by
  exact radial_smooth_path_of_high_order_regularized_affine_generator A d hT hTH B hL hB
    (annular_toEnergy_smooth hx) u V hStart hu hEq hBound hDefect

end QG.Scalar.Geometry.Dirichlet
