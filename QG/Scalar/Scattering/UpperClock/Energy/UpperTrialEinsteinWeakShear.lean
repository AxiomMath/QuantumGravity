import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

/-! Each of the three slots of the literal Einstein shear may carry the
single order-two norm in the trilinear weak estimate. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private shear shearAdjoint shear_apply shearAdjoint_pair weakPair_symmetric
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private abbrev E := ↥freeSpace

private def weakHilbert : E →L[ℝ] HilbertPhase :=
  phaseEquiv.symm.toContinuousLinearMap ∘L trialDeweightCoordinates ∘L freeSpace.subtypeL

private def weakNorm (z : E) : ℝ := ‖weakHilbert z‖

private theorem weakNorm_nonneg (z : E) : 0 ≤ weakNorm z := norm_nonneg _

private theorem weakPair_abs (u v : E) :
    |trialWeakPhasePair u v| ≤ 2 * (weakNorm u * weakNorm v) := by
  change |2 * ⟪weakHilbert u, weakHilbert v⟫_ℝ| ≤ _
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

private theorem weakPair_self (u : E) :
    trialWeakPhasePair u u = 2 * weakNorm u ^ 2 := by
  change 2 * ⟪weakHilbert u, weakHilbert u⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq]
  rfl

private theorem weakNorm_physical {y : Amp} (hy : X 2 y) :
    weakNorm (trialStrongPoint hy) = normAmp y := by
  have h := weakPair_self (trialStrongPoint hy)
  rw [trialWeakPhasePair_physical hy hy, pair_norm_sq (amplitude_norm_of_X hy).1,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h
  exact (sq_eq_sq₀ (weakNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h.symm)

private theorem symmetric_weakNorm (T : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (hT : ‖T‖ ≤ C)
    (hs : ∀ u v, trialWeakPhasePair (T u) v = trialWeakPhasePair (T v) u)
    (u : E) : weakNorm (T u) ≤ C * weakNorm u := by
  classical
  let lift (v : E) := (freeSpace_realize v.property).choose
  have hl (v : E) : X 2 (lift v) := (freeSpace_realize v.property).choose_spec.1
  have hc (v : E) : coordinates 2 (lift v) = (v : Phase) :=
    (freeSpace_realize v.property).choose_spec.2
  have hp (v : E) : trialStrongPoint (hl v) = v := Subtype.ext (hc v)
  let L (v : Amp) : Amp := if hv : X 2 v then lift (T (trialStrongPoint hv)) else 0
  have hL (v : Amp) (hv : X 2 v) : L v = lift (T (trialStrongPoint hv)) := by
    simp only [L, dite_eq_left hv]
  have hLx (v : Amp) (hv : X 2 v) : X 2 (L v) := by
    rw [hL v hv]
    exact hl _
  have hLp (v : Amp) (hv : X 2 v) : trialStrongPoint (hLx v hv) = T (trialStrongPoint hv) := by
    apply Subtype.ext
    change coordinates 2 (L v) = _
    rw [hL v hv, hc]
  have hb (v : Amp) (hv : X 2 v) :
      X 2 (L v) ∧ ‖coordinates 2 (L v)‖ ≤ C * ‖coordinates 2 v‖ := by
    refine ⟨hLx v hv, ?_⟩
    rw [hL v hv, hc]
    change ‖T (trialStrongPoint hv)‖ ≤ C * ‖trialStrongPoint hv‖
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hS (v w : Amp) (hv : X 2 v) (hw : X 2 w) :
      (pairAmp (L v) w).re = (pairAmp (L w) v).re := by
    have he := hs (trialStrongPoint hv) (trialStrongPoint hw)
    rw [← hLp v hv, ← hLp w hw, trialWeakPhasePair_physical, trialWeakPhasePair_physical] at he
    linarith
  have h := symmetric_X2_bound L hC hb hS (lift u) (hl u)
  rw [← weakNorm_physical (hLx (lift u) (hl u)), ← weakNorm_physical (hl u),
    hLp (lift u) (hl u), hp u] at h
  exact h

private theorem adjoint_weakNorm (T A : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (hT : ‖T‖ ≤ C) (hA : ‖A‖ ≤ C)
    (hpair : ∀ u v, trialWeakPhasePair (A u) v = trialWeakPhasePair u (T v))
    (v : E) : weakNorm (T v) ≤ C * weakNorm v := by
  have h := symmetric_weakNorm (A.comp T) (sq_nonneg C)
    ((ContinuousLinearMap.opNorm_comp_le A T).trans
      (by simpa only [pow_two] using mul_le_mul hA hT (norm_nonneg T) hC))
    (fun u w => by
      change trialWeakPhasePair (A (T u)) w = trialWeakPhasePair (A (T w)) u
      rw [hpair, hpair, weakPair_symmetric]) v
  have he := (hpair (T v) v).symm
  rw [weakPair_self] at he
  have hl := weakPair_abs (A (T v)) v
  rw [← he] at hl
  rw [abs_of_nonneg (by positivity)] at hl
  change weakNorm (A (T v)) ≤ C ^ 2 * weakNorm v at h
  have hs := hl.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (weakNorm_nonneg _)) (by norm_num : 0 ≤ (2 : ℝ)))
  apply (sq_le_sq₀ (weakNorm_nonneg _) (mul_nonneg hC (weakNorm_nonneg _))).mp
  rw [mul_pow]
  nlinarith only [hs]

private def shearDifferential (c : Constants) (u : E) : E →L[ℝ] E :=
  shear c u + (shear c).flip u

private theorem shearDifferential_apply (c : Constants) (u v : E) :
    shearDifferential c u v = shear c u v + shear c v u := rfl

private theorem trialEinsteinShearWeak_trilinear (c : Constants) :
    ∃ C > 0, ∀ z v g : E,
      |trialWeakPhasePair g (shearDifferential c z v)| ≤ C * (‖z‖ * weakNorm v * weakNorm g) ∧
      |trialWeakPhasePair g (shearDifferential c z v)| ≤ C * (‖v‖ * weakNorm z * weakNorm g) ∧
      |trialWeakPhasePair g (shearDifferential c z v)| ≤ C * (‖g‖ * weakNorm z * weakNorm v) := by
  let S : E →L[ℝ] E →L[ℝ] E := shear c
  let A : E →L[ℝ] E →L[ℝ] E := shearAdjoint c
  have bound (B : E →L[ℝ] E →L[ℝ] E) : ∃ C > 0, ∀ x y : E, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖ :=
    (ContinuousLinearMap.isBoundedBilinearMap (𝕜 := ℝ) (E := E) (F := E) (G := E) B).bound
  obtain ⟨s, hs, hS⟩ := bound S
  obtain ⟨a, ha, hA⟩ := bound A
  let D := max (2 * s) a
  have hD : 0 < D := ha.trans_le (le_max_right _ _)
  have hp₁ : 2 * s ≤ D := le_max_left _ _
  have hp₂ : a ≤ D := le_max_right _ _
  refine ⟨2 * D, by positivity, ?_⟩
  have h (z v : E) : weakNorm (shearDifferential c z v) ≤ (D * ‖z‖) * weakNorm v := by
    apply adjoint_weakNorm (shearDifferential c z) (shearAdjoint c z) (by positivity)
    · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro w
      rw [shearDifferential_apply]
      calc
        _ ≤ ‖S z w‖ + ‖S w z‖ := norm_add_le _ _
        _ ≤ (2 * s) * ‖z‖ * ‖w‖ := (add_le_add (hS z w) (hS w z)).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₁ (norm_nonneg _)) (norm_nonneg _)
    · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro w
      exact (hA z w).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₂ (norm_nonneg _)) (norm_nonneg _))
    · intro u v
      rw [shearDifferential_apply]
      exact shearAdjoint_pair c z u v
  intro z v g
  have hz : |trialWeakPhasePair g (shearDifferential c z v)| ≤
      (2 * D) * (‖z‖ * weakNorm v * weakNorm g) := by
    rw [weakPair_symmetric]
    exact (weakPair_abs _ _).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h z v) (weakNorm_nonneg _)) (by norm_num : 0 ≤ (2 : ℝ))).trans_eq (by ring))
  have hv : |trialWeakPhasePair g (shearDifferential c z v)| ≤
      (2 * D) * (‖v‖ * weakNorm z * weakNorm g) := by
    rw [shearDifferential_apply, add_comm, ← shearDifferential_apply]
    rw [weakPair_symmetric]
    exact (weakPair_abs _ _).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h v z) (weakNorm_nonneg _)) (by norm_num : 0 ≤ (2 : ℝ))).trans_eq (by ring))
  have hs (u w : E) : trialWeakPhasePair ((shearAdjoint c).flip g u) w =
      trialWeakPhasePair ((shearAdjoint c).flip g w) u := by
    change trialWeakPhasePair (shearAdjoint c u g) w = trialWeakPhasePair (shearAdjoint c w g) u
    rw [shearAdjoint_pair, shearAdjoint_pair, add_comm (shear c u w)]
  have hAg : ‖(shearAdjoint c).flip g‖ ≤ D * ‖g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖A u g‖ ≤ D * ‖g‖ * ‖u‖
    refine (hA u g).trans ?_
    rw [mul_right_comm a]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₂ (norm_nonneg _)) (norm_nonneg _)
  have hg := symmetric_weakNorm ((shearAdjoint c).flip g) (C := D * ‖g‖) (by positivity) hAg hs z
  refine ⟨hz, hv, ?_⟩
  change weakNorm (shearAdjoint c z g) ≤ D * ‖g‖ * weakNorm z at hg
  rw [shearDifferential_apply, ← shearAdjoint_pair]
  exact (weakPair_abs _ _).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hg (weakNorm_nonneg _)) (by norm_num : 0 ≤ (2 : ℝ))).trans_eq (by ring))

/-- The physical real pairing of both polarized slots of the uncut
quadratic Einstein shear, on Cartesian Fourier volume, obeys the three
weak estimates with one uniform constant. -/
theorem trialEinsteinShearWeak (c : Constants) :
    ∃ C > 0, ∀ {z v g : Amp} (_hz : X 2 z) (_hv : X 2 v) (_hg : X 2 g),
      let S₁ := trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 z))
        (trialStrongWhiteInput (coordinates 2 v))
      let S₂ := trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 v))
        (trialStrongWhiteInput (coordinates 2 z))
      let P := |(pairAmp g (trialEnergyConfiguration S₁ + trialEnergyConfiguration S₂)).re|
      P ≤ C * (xNorm 2 z * normAmp v * normAmp g) ∧
      P ≤ C * (xNorm 2 v * normAmp z * normAmp g) ∧
      P ≤ C * (xNorm 2 g * normAmp z * normAmp v) := by
  obtain ⟨C, hC, h⟩ := trialEinsteinShearWeak_trilinear c
  refine ⟨C / 2, half_pos hC, ?_⟩
  intro z v g hz hv hg
  let S₁ := trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 z))
    (trialStrongWhiteInput (coordinates 2 v))
  let S₂ := trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 v))
    (trialStrongWhiteInput (coordinates 2 z))
  let Q := (pairAmp g (trialEnergyConfiguration S₁ + trialEnergyConfiguration S₂)).re
  have hxy : trialWeakPhasePair (trialStrongPoint hg)
      (shearDifferential c (trialStrongPoint hz) (trialStrongPoint hv)) = 2 * Q := by
    rw [shearDifferential_apply, map_add, shear_apply c hz hv, shear_apply c hv hz]
    simp only [trialWeakPhasePair_physical, Q]
    rw [pair_add_right (amplitude_norm_of_X (trialEnergyConfiguration_X S₁)).1
      (amplitude_norm_of_X (trialEnergyConfiguration_X S₂)).1 (amplitude_norm_of_X hg).1, Complex.add_re, mul_add]
  obtain ⟨h₁, h₂, h₃⟩ := h (trialStrongPoint hz) (trialStrongPoint hv) (trialStrongPoint hg)
  simp only [hxy, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
    weakNorm_physical] at h₁ h₂ h₃
  have step {y : Amp} (hy : X 2 y) {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p)
      (hbound : 2 * |Q| ≤ C * (‖trialStrongPoint hy‖ * n * p)) :
      |Q| ≤ C / 2 * (xNorm 2 y * n * p) := by
    have h' := hbound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coordinates_norm_le_xNorm hy) hn) hp) hC.le)
    linarith only [h']
  exact ⟨step hz (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h₁,
    step hv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h₂,
    step hg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h₃⟩

end QG.Scalar.Scattering
