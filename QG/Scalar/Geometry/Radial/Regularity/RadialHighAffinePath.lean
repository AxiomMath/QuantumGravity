import QG.Scalar.Geometry.Radial.Regularity.RadialHighAffineStability
import QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseCongruence

/-! The selected signed uncut path from uniform higher cutoff bounds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

open private radial_toEnergy_toAmp radial_high_inv_tendsto_zero from QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit
open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification

set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On a fixed signed slab, the two cutoff solutions differ by the two
high-frequency defects of the same uncut generator. The signed forced
physical energy yields a quantitative Cauchy estimate. -/
theorem radial_affine_phase_cauchy_of_defects (A : Canonical.BH.Continuation g J)
    (d H : ℝ) {L : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase)
    (hL : ∀ s ∈ Icc (-H) H, ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      (B s (coordinates 7 y) = coordinates 6 (L s y)) ∧
      RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y)))
    {A₀ A₁ : ℝ} (_hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    {x : Amp} (hx : SmoothEnergy x) (u : ℕ → ℝ → Amp) (V : ℕ → ℝ → Phase)
    (hStart : ∀ n, xNorm 6 (u n 0 - x) ≤ A₀ * (2*((n : ℝ)+1)⁻¹))
    (hu : ∀ n s, SmoothEnergy (u n s))
    (hEq : ∀ n s, s ∈ Icc (-H) H →
      HasDerivAt (fun r => coordinates 6 (u n r)) (V n s) s)
    (hDefect : ∀ n s, s ∈ Icc (-H) H →
      ‖V n s - coordinates 6 (L s (u n s))‖ ≤ (2*((n : ℝ)+1)⁻¹) * A₁) :
    ∃ C₂ ≥ (0 : ℝ), ∀ n j, ∀ s ∈ Icc (-H) H,
      normAmp (u n s - u j s) ≤ C₂ * (2*((n : ℝ)+1)⁻¹ + 2*((j : ℝ)+1)⁻¹) := by
  obtain ⟨C₀,hC₀,C₁,hC₁,hStable⟩ := radial_affine_forced_stability A d H
  let c := C₀ * A₀ ^ 2 + C₁ * A₁ ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨Real.sqrt c,Real.sqrt_nonneg _,fun n j s hs => ?_⟩
  let q (n : ℕ) : ℝ := 2*((n : ℝ)+1)⁻¹
  let a := q n + q j
  have hq (k : ℕ) : 0 ≤ q k := by dsimp [q]; positivity
  have ha : 0 ≤ a := add_nonneg (hq n) (hq j)
  let v (r : ℝ) := u n r - u j r
  let w (r : ℝ) := toAmp units (v r)
  have hSmooth (r : ℝ) : SmoothEnergy (v r) := fun m => x_sub (hu n r m) (hu j r m)
  have hvw (r : ℝ) : toEnergy units (w r) =ᵐ[volume] v r := radial_toEnergy_toAmp _
  have hw (r : ℝ) : SmoothEnergy (toEnergy units (w r)) :=
    fun m => x_of_ae (hSmooth r m) (hvw r).symm
  have hNorm (r : ℝ) : xNorm 6 (toEnergy units (w r)) = xNorm 6 (v r) :=
    QG.Scalar.Geometry.xNorm_eq_of_ae _ (hvw r)
  let F (r : ℝ) := coordinates 6 (L r (v r))
  let E (r : ℝ) :=
    (V n r - coordinates 6 (L r (u n r))) - (V j r - coordinates 6 (L r (u j r)))
  have hRead (r : ℝ) (hr : r ∈ Icc (-H) H) :
      RadialAffinePhaseRate A (d+r) (toEnergy units (w r)) (F r) :=
    radial_affine_phase_rate_congr (hSmooth r) (hw r) (hvw r).symm (hL r hr _ (hSmooth r)).2.2
  have hDeriv (r : ℝ) (hr : r ∈ Icc (-H) H) :
      HasDerivAt (fun t => coordinates 6 (toEnergy units (w t))) (F r + E r) r := by
    have hGen : F r = coordinates 6 (L r (u n r)) - coordinates 6 (L r (u j r)) := by
      dsimp only [F]
      rw [← (hL r hr _ (hSmooth r)).2.1, ← (hL r hr _ (hu n r)).2.1,
        ← (hL r hr _ (hu j r)).2.1,← map_sub,coordinates_sub (hu n r 7) (hu j r 7)]
    have hD := (hEq n r hr).sub (hEq j r hr)
    apply (hD.congr_deriv (by rw [hGen]; dsimp only [E]; abel)).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by
      dsimp only [Pi.sub_apply]
      rw [SmallBranch.coordinates_congr (hw t 6) (hSmooth t 6) (hvw t),
        coordinates_sub (hu n t 6) (hu j t 6)]
  have hE (r : ℝ) (hr : r ∈ Icc (-H) H) : ‖E r‖ ≤ A₁ * a := by
    exact (norm_sub_le _ _).trans ((add_le_add (hDefect n r hr) (hDefect j r hr)).trans_eq (by dsimp [a,q]; ring))
  have hInit : xNorm 6 (v 0) ≤ A₀ * a := by
    change xNorm 6 (u n 0 - u j 0) ≤ _
    rw [show u n 0 - u j 0 = (u n 0 - x) - (u j 0 - x) by abel]
    exact (xNorm_sub_le_add (x_sub (hu n 0 6) (hx 6)) (x_sub (hu j 0 6) (hx 6))).trans
      ((add_le_add (hStart n) (hStart j)).trans_eq (by dsimp only [a,q]; ring))
  have hSq := hStable w F E (mul_nonneg hA₁ ha)
    (fun r hr => ⟨hw r,hDeriv r hr,hRead r hr,hE r hr⟩) s hs
  rw [hNorm s,hNorm 0] at hSq
  have hFinal : xNorm 6 (v s) ^ 2 ≤ (Real.sqrt c * a) ^ 2 := by
    refine hSq.trans ?_
    rw [show (Real.sqrt c * a)^2 = c*a^2 by rw [mul_pow,Real.sq_sqrt hc]]
    calc
      _ ≤ C₀ * (A₀ * a) ^ 2 + C₁ * (A₁ * a) ^ 2 := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (xNorm_nonneg _ _) hInit 2) hC₀) _
      _ = _ := by dsimp [c]; ring
  exact (amplitude_norm_of_order (hSmooth s 6)).2.trans
    (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (Real.sqrt_nonneg _) ha) hFinal)

/-- Pass from smooth upper-frequency approximations of the actual selected
generator to the all-order signed phase path for an original annular input.
The higher a priori bounds and consistency of the regularized generator
are used on a buffered interval. -/
theorem radial_signed_path_of_regularized_affine_generator
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H)
    {L : ℝ → Amp → Amp} (B : ℕ → ℝ → Phase →L[ℝ] Phase)
    (hL : ∀ s ∈ Icc (-H) H, ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      (∀ m, B m s (coordinates (m+1) y) = coordinates m (L s y)) ∧
      RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y)))
    (hB : ∀ m, ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-H) H, ‖B m s‖ ≤ C)
    {x : Amp} (hx : Annular x) (u : ℕ → ℝ → Amp) (V : ℕ → ℕ → ℝ → Phase)
    (hStart : ∃ C ≥ (0 : ℝ), ∀ n, xNorm 6 (u n 0 - toEnergy units x) ≤ C * (2*((n : ℝ)+1)⁻¹))
    (hu : ∀ n s, SmoothEnergy (u n s))
    (hEq : ∀ n s, s ∈ Icc (-H) H → ∀ m,
      HasDerivAt (fun r => coordinates m (u n r)) (V n m s) s)
    (hBound : ∀ m, ∃ K : ℝ, ∀ n s, s ∈ Icc (-H) H → xNorm m (u n s) ≤ K)
    (hDefect : ∀ m, ∃ K ≥ (0 : ℝ), ∀ n s, s ∈ Icc (-H) H →
      ‖V n m s - coordinates m (L s (u n s))‖ ≤ (2*((n : ℝ)+1)⁻¹) * K) :
    ∃ w : ℝ → Amp, ∃ F : ℕ → ℝ → Phase, w 0 =ᵐ[volume] x ∧
      ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧
        (∀ m, HasDerivAt (fun r => coordinates m (toEnergy units (w r))) (F m s) s) ∧
        RadialAffinePhaseRate A (d+s) (toEnergy units (w s)) (F 6 s) := by
  let y := toEnergy units x
  have hy : SmoothEnergy y := annular_toEnergy_smooth hx
  obtain ⟨C₀,hC₀,hStart⟩ := hStart
  obtain ⟨C₁,hC₁,hDefect₆⟩ := hDefect 6
  obtain ⟨C₂,hC₂,hCauchy⟩ := radial_affine_phase_cauchy_of_defects A d H (B 6)
    (fun s hs z hz => ⟨(hL s hs z hz).1,(hL s hs z hz).2.1 6,(hL s hs z hz).2.2⟩)
    hC₀ hC₁ hy u (fun n => V n 6) hStart hu (fun n s hs => hEq n s hs 6) hDefect₆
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
  have hDefectLimit (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-H) H, ‖V n m s - coordinates m (L s (u n s))‖ < ε := by
    obtain ⟨K, _, hK⟩ := hDefect m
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
  obtain ⟨f,hf₀,hSmooth,_,hDeriv⟩ := radial_phase_limit_of_vanishing_defect B hT hTH
    (fun s hs z hz => ⟨(hL s hs z hz).1,(hL s hs z hz).2.1⟩)
    hB hy u hLimitStart V (fun n s _ => hu n s) hEq hDefectLimit hBound hPhysical
  have hRead (s : ℝ) (hs : s ∈ Icc (-T) T) {z z' : Amp}
      (hz : SmoothEnergy z) (hz' : SmoothEnergy z') (he : z =ᵐ[volume] z') :
      RadialAffinePhaseRate A (d+s) z' (coordinates 6 (L s z)) := by
    have hl : s ∈ Icc (-H) H := Icc_subset_Icc (by linarith) hTH.le hs
    exact radial_affine_phase_rate_congr hz hz' he (hL s hl z hz).2.2
  obtain ⟨w,F,hw₀,hw⟩ := radial_affine_path_of_uncut_energy A d hTH f hf₀ hSmooth hDeriv hRead
  exact ⟨w,fun m s => coordinates m (L s (f s)),hw₀,fun s hs => by
    obtain ⟨hSm,hD,hF,hRate⟩ := hw s hs
    refine ⟨hSm,hD,?_⟩
    change RadialAffinePhaseRate A (d+s) (toEnergy units (w s)) (coordinates 6 (L s (f s)))
    exact hF ▸ hRate⟩

end QG.Scalar.Geometry.Dirichlet
