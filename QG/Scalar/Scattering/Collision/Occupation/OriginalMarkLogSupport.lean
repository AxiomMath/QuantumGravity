import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
import QG.Scalar.Scattering.Collision.Occupation.MarkedLogDerivative

/-! Uniform radial cutoff prices and the closed support of the original-mark jets. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private originalMarkCosine originalMarkShape originalMarkLogWindow originalMark_dilate_logWindow
  contDiff_originalMarkLogWindow from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
open private eventuallyEq_chi_affine_clip from QG.Scalar.Scattering.Collision.Occupation.MarkedLogDerivative

private theorem eventuallyEq_step_exp_clip (a d : ℝ) :
    (fun h : ℝ => step (Real.exp (d*h)*a)) =ᶠ[𝓝 0]
      fun h => step (Real.exp (d*h)*min a 3) := by
  by_cases ha : a ≤ 3
  · simp [min_eq_left ha]
  have hc (a' : ℝ) (h' : 2 < a') : ∀ᶠ h : ℝ in 𝓝 0, 2 < Real.exp (d*h)*a' := by
    have hf : ContinuousAt (fun h : ℝ => Real.exp (d*h)*a') 0 := by fun_prop
    exact hf (Ioi_mem_nhds (by simpa using h'))
  rw [min_eq_right (le_of_not_ge ha)]
  filter_upwards [hc a (by linarith), hc 3 (by norm_num)] with h hh hh'
  rw [step_one _ hh.le, step_one _ hh'.le]

private abbrev OriginalMarkCutoffParams := ℝ × ℝ × ℝ × ℝ × ℝ

private def originalMarkCutoffFamily (A : CollisionData) (z : ℝ × OriginalMarkCutoffParams) : ℝ :=
  let h := z.1
  let t := z.2.1
  let u := z.2.2.1
  let v := z.2.2.2.1
  let b := z.2.2.2.2.1
  let d := z.2.2.2.2.2
  Real.exp (3*h) * A.ceiling (t*Real.exp h) * A.χ (b - h*d) *
    (step (Real.exp (-6*h)*u) * (1 - step (Real.exp (-4*h)*v)))

private theorem contDiff_originalMarkCutoffFamily (A : CollisionData) (k : ℕ) :
    ContDiff ℝ k (originalMarkCutoffFamily A) := by
  unfold originalMarkCutoffFamily
  dsimp only
  exact (((by fun_prop : ContDiff ℝ k (fun z : ℝ × OriginalMarkCutoffParams => Real.exp (3*z.1))).mul
    ((A.windows.1 k).2.comp (by fun_prop))).mul ((A.smooth k).comp (by fun_prop))).mul
    (((step_smooth k).comp (by fun_prop)).mul (contDiff_const.sub ((step_smooth k).comp (by fun_prop))))

theorem exists_bound_iteratedDeriv_originalMarkLogWindow (A : CollisionData)
    (hA : A.ratio = ratio) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (t ρ b : ℝ), t ∈ Ioc (0 : ℝ) (1/2) → 0 ≤ ρ →
      0 ≤ 1-b^2 → |iteratedDeriv k (originalMarkLogWindow A t ρ b) 0| ≤ C := by
  let F := originalMarkCutoffFamily A
  let R : Set OriginalMarkCutoffParams :=
    Icc 0 (1/2) ×ˢ Icc 0 3 ×ˢ Icc 0 3 ×ˢ Icc 0 3 ×ˢ Icc 0 1
  have hR : IsCompact R := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hF := contDiff_originalMarkCutoffFamily A k
  let j : ℝ →L[ℝ] ℝ × OriginalMarkCutoffParams := (ContinuousLinearMap.id ℝ ℝ).prod 0
  let G (p : OriginalMarkCutoffParams) := ‖iteratedFDeriv ℝ k F (0,p)‖
  have hG : Continuous G := (hF.continuous_iteratedFDeriv (by simp)).comp
    (continuous_const.prodMk continuous_id) |>.norm
  obtain ⟨C,hC⟩ := hR.bddAbove_image hG.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ρ b ht hρ hb
  let u := ρ / t^6
  let v := 2*ρ / t^4
  let d := 1-b^2
  let z := (1-Real.log t)*d
  let p : OriginalMarkCutoffParams := (t,min u 3,min v 3,min (max z 0) 3,d)
  have hp : p ∈ R :=
    ⟨⟨ht.1.le,ht.2⟩,
      ⟨le_min (by unfold u; positivity [ht.1]) (by norm_num),min_le_right _ _⟩,
      ⟨le_min (by unfold v; positivity [ht.1]) (by norm_num),min_le_right _ _⟩,
      ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩,
      ⟨hb, by nlinarith [sq_nonneg b]⟩⟩
  have hloc : originalMarkLogWindow A t ρ b =ᶠ[𝓝 0] fun h => F (j h + (0,p)) := by
    filter_upwards [eventuallyEq_step_exp_clip u (-6), eventuallyEq_step_exp_clip v (-4),
      eventuallyEq_chi_affine_clip A z d] with h hu hv hz
    simp only [originalMarkLogWindow,F,originalMarkCutoffFamily,j,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, Prod.mk_add_mk, add_zero, zero_add, p, hA,ratio]
    have h₁ : ρ / (t * Real.exp h)^6 = Real.exp (-6*h)*u := by
      rw [show -6*h = -(6*h) by ring, Real.exp_neg, show Real.exp (6*h) = (Real.exp h)^6 from Real.exp_nat_mul h 6]
      dsimp [u]
      rw [mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring
    have h₂ : 2*ρ / (t * Real.exp h)^4 = Real.exp (-4*h)*v := by
      rw [show -4*h = -(4*h) by ring, Real.exp_neg, show Real.exp (4*h) = (Real.exp h)^4 from Real.exp_nat_mul h 4]
      dsimp [v]
      rw [mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring
    have h₃ : (1-b^2)*(1-(Real.log t+h)) = z-h*d := by dsimp [z,d]; ring
    rw [h₁,h₂,h₃,hu,hv,hz]
  rw [hloc.iteratedDeriv_eq k]
  let Fp : ℝ × OriginalMarkCutoffParams → ℝ := fun x => F (x+(0,p))
  have hFp : ContDiff ℝ k Fp := hF.comp (by fun_prop)
  change |iteratedDeriv k (Fp ∘ j) 0| ≤ _
  rw [iteratedDeriv, j.iteratedFDeriv_comp_right hFp 0 (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  change |iteratedFDeriv ℝ k (fun x => F (x+(0,p))) 0 (fun _ => j 1)| ≤ _
  rw [iteratedFDeriv_comp_add_right, zero_add, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k F (0,p)‖ * ∏ _ : Fin k, ‖j 1‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = G p := by
      have hj : ‖j 1‖ = 1 := by
        change ‖((1 : ℝ), (0 : OriginalMarkCutoffParams))‖ = 1
        simp [Prod.norm_def]
      simp [hj,G]
    _ ≤ _ := (hC ⟨p,hp,rfl⟩).trans (le_max_left _ _)

theorem originalMarkLogWindow_closed_support (A : CollisionData)
    {t ρ b : ℝ} (ht : 0 < t) (hsup : (0 : ℝ) ∈ tsupport (originalMarkLogWindow A t ρ b)) :
    t ≤ 1/2 ∧ t^6 ≤ ρ ∧ ρ ≤ t^4 ∧ 1 ≤ (1-b^2)*(1-Real.log t) := by
  have hf : ∃ᶠ h in 𝓝 0, originalMarkLogWindow A t ρ b h ≠ 0 :=
    mem_closure_iff_frequently.mp hsup
  have hlocal (h : ℝ) (hh : originalMarkLogWindow A t ρ b h ≠ 0) :
      t * Real.exp h < 1/2 ∧ (t*Real.exp h)^6 ≤ ρ ∧ ρ ≤ (t*Real.exp h)^4 ∧
        1 < (1-b^2)*(1-(Real.log t+h)) := by
    have h₀ : 0 < t*Real.exp h := mul_pos ht (Real.exp_pos h)
    have hceiling : t*Real.exp h < 1/2 := by
      by_contra! hh'
      exact hh (by simp [originalMarkLogWindow, A.windows.2.2.1 _ hh'])
    have hsoft : A.ratio (t*Real.exp h) ρ ≠ 0 := right_ne_zero_of_mul hh
    have hband := (A.windows.2.2.2 _ ⟨h₀,hceiling⟩).1 (subset_tsupport _ hsoft)
    have hang : 1 < (1-b^2)*(1-(Real.log t+h)) := by
      by_contra! ha
      exact hh (by simp [originalMarkLogWindow, A.step.2.1 _ ha])
    exact ⟨hceiling,hband.1,hband.2,hang⟩
  have hscale : Continuous (fun h : ℝ => t * Real.exp h) := by fun_prop
  have hang : Continuous (fun h : ℝ => (1-b^2)*(1-(Real.log t+h))) := by fun_prop
  have hpow (n : ℕ) : Tendsto (fun h : ℝ => (t*Real.exp h)^n) (𝓝 0) (𝓝 (t^n)) := by
    have h : Continuous (fun h : ℝ => (t * Real.exp h)^n) := hscale.pow n
    simpa only [Real.exp_zero,mul_one] using h.tendsto 0
  refine ⟨le_of_tendsto_of_frequently ?_ (hf.mono fun h hh => (hlocal h hh).1.le),
    le_of_tendsto_of_frequently (hpow 6) (hf.mono fun h hh => (hlocal h hh).2.1),
    ge_of_tendsto_of_frequently (hpow 4) (hf.mono fun h hh => (hlocal h hh).2.2.1),
    ge_of_tendsto_of_frequently ?_ (hf.mono fun h hh => (hlocal h hh).2.2.2.le)⟩
  · simpa only [Real.exp_zero,mul_one] using hscale.tendsto 0
  · simpa only [add_zero] using hang.tendsto 0

theorem originalMarkRelativeLogSlot_eq_window (A : CollisionData) (c : Constants)
    (k : ℕ) (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis) (hp : total p ∈ futureCone) :
    originalMarkRelativeLogSlot A c k p q a i j =
      iteratedDeriv k (originalMarkLogWindow A (invariantMass (total p) / c.mass)
        (markedRho p q a) (originalMarkCosine p q a)) 0 * originalMarkShape c p q a i j := by
  rw [originalMarkRelativeLogSlot, ite_eq_left hp]
  simp_rw [originalMark_dilate_logWindow A c p q a i j hp]
  exact iteratedDeriv_mul_const_field
    (originalMarkLogWindow A _ _ _) (originalMarkShape c p q a i j)

theorem originalMarkRelativeLogSlot_closed_support (A : CollisionData) (c : Constants)
    (k : ℕ) (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis) (hp : total p ∈ futureCone)
    (hJ : originalMarkRelativeLogSlot A c k p q a i j ≠ 0) :
    let t := invariantMass (total p) / c.mass
    let ρ := markedRho p q a
    let b := originalMarkCosine p q a
    t ≤ 1/2 ∧ t^6 ≤ ρ ∧ ρ ≤ t^4 ∧ 1 ≤ (1-b^2)*(1-Real.log t) := by
  intro t ρ b
  have ht : 0 < t := div_pos (invariantMass_pos_of_future _ hp) (planck_pos c)
  apply originalMarkLogWindow_closed_support A ht
  by_contra hsup
  have h0 : originalMarkLogWindow A t ρ b =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp hsup
  rw [originalMarkRelativeLogSlot_eq_window A c k p q a i j hp] at hJ
  change iteratedDeriv k (originalMarkLogWindow A t ρ b) 0 * _ ≠ 0 at hJ
  rw [h0.iteratedDeriv_eq k] at hJ
  change iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) 0 * _ ≠ 0 at hJ
  rw [iteratedDeriv_fun_const_zero, zero_mul] at hJ
  exact hJ rfl

end QG.Scalar.Scattering
