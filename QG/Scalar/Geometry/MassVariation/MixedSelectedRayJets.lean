import QG.Scalar.Geometry.MassVariation.MixedCompactGraph
import QG.Scalar.Geometry.MassVariation.ImplicitRayJets

/-! Uniform parameter derivatives of the actual selected order-six rays. -/

noncomputable section

open Filter Metric Set ContinuousLinearMap
open scoped ContDiff NNReal Topology InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open private norm_fderiv_sub_ball_of_second_bound
  from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactCriterion

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

/-- The order-six directions whose signed parameter interval is uniform. -/
abbrev MixedUnitDirection := {w : Amp // SmoothEnergy w ∧ xNorm 6 w ≤ 1}

/-- One signed interval and derivative bound through order three on a
compact date set. The ray represents the literal selected auxiliary
increment, with the affine free component in order-six coordinates.
The radius can be chosen inside any prescribed positive parameter ball. -/
theorem continuation_selected_mixed_ray_uniformJets
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > (0 : ℝ), ∃ ray : (K × MixedUnitDirection) → ℝ → StrongPhaseSixParameter,
      UniformFrechetBounds 3 (ball 0 r) ray ∧
      ∀ i s, s ∈ ball (0 : ℝ) r →
        ray i s ∈ ball 0 ρ ∧
        (ray i s).1 = s • coordinates 6 i.2.val ∧
        phaseSixAuxiliary (A.a i.1) (ray i s) = A.solve i.1 (A.y i.1 + s • i.2.val) ∧
        Energy.Stationary units (A.y i.1 + s • i.2.val) 0
          (A.solve i.1 (A.y i.1 + s • i.2.val)) := by
  classical
  obtain ⟨e,he,L,hGraph⟩ := continuation_selected_mixed_compact A hK 3
  obtain ⟨R,hR,F,hF,hPhysical⟩ := continuationCentre_phaseSixUniformResidual_on_compact A hK 3
  obtain ⟨B,hB,hBound⟩ := hF.bounds
  obtain ⟨C,hC,hInv⟩ := continuation_centre_uniform_strong_inverse_on_compact A hK
  have hCentre (t : K) (u : StrongAux) : ‖u‖ ≤ C * ‖fderiv ℝ (F t) 0 (0,u)‖ := by
    obtain ⟨T,hT,hTi⟩ := hInv t t.2
    have hh := continuationCentre_phaseSixResidual_verticalDerivative A t (by decide : (3 : ℕ) ≠ 0)
      hR (F t) (hPhysical t) u
    have hEq : fderiv ℝ (F t) 0 (0,u) = T u :=
      strongAuxiliaryForget_injective (hh.trans (hT u).symm)
    rw [hEq]
    have hp := T.symm.toContinuousLinearMap.le_opNorm (T u)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right hTi (norm_nonneg _))
  have hBounds (t : K) (z : StrongPhaseSixParameter) (hz : z ∈ ball 0 R) (k : ℕ) (hk : k ≤ 3) :
      ‖iteratedFDeriv ℝ k (F t) z‖ ≤ B := by
    rw [← iteratedFDerivWithin_of_isOpen _ isOpen_ball hz]
    exact hBound t z hz k hk
  let L₁ := (L : ℝ) + 1
  let cap := 1/(2*(C+1)*(B+1))
  let r := min e (min R (min ρ cap)) / L₁
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  have hLone : 1 ≤ L₁ := by dsimp [L₁]; linarith [L.coe_nonneg]
  have hLle : (L : ℝ) ≤ L₁ := by dsimp [L₁]; linarith
  have hcap : 0 < cap := by dsimp [cap]; positivity
  have hmin : 0 < min e (min R (min ρ cap)) := lt_min he (lt_min hR (lt_min hρ hcap))
  have hr : 0 < r := div_pos hmin hL₁
  have hrE : r ≤ e := (div_le_self hmin.le hLone).trans (min_le_left _ _)
  have hSmall (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) :
      L₁*‖s‖ < min e (min R (min ρ cap)) := by
    rw [mem_ball,dist_zero_right] at hs
    simpa only [mul_comm ‖s‖ L₁] using (lt_div_iff₀ hL₁).mp hs
  have hVertical (t : K) (z : StrongPhaseSixParameter) (hz : z ∈ ball 0 R)
      (hs : ‖z‖ ≤ cap) (u : StrongAux) : ‖u‖ ≤ (2*C) * ‖fderiv ℝ (F t) z (0,u)‖ := by
    have hm := norm_fderiv_sub_ball_of_second_bound hR
      ((hPhysical t).1.of_le (by norm_num)) (fun x hx => hBounds t x hx 2 (by decide)) z hz
    have hPert : C*(B*‖z‖) ≤ 1/2 := by
      rw [← mul_assoc]
      calc
        C*B*‖z‖ ≤ (C+1)*(B+1)*cap := by gcongr <;> linarith
        _ = _ := by dsimp [cap]; field_simp
    exact vertical_inverse_bound_of_perturbation hC (hCentre t) hm hPert u
  choose Z hZ₀ hZS hZL hSelect hEndpoint using hGraph
  let p (i : K × MixedUnitDirection) (s : ℝ) := s • coordinates 6 i.2.val
  let ray (i : K × MixedUnitDirection) (s : ℝ) : StrongPhaseSixParameter :=
    (p i s,Z i.1 (p i s))
  have hv (i : K × MixedUnitDirection) : ‖coordinates 6 i.2.val‖ ≤ 1 :=
    (coordinates_norm_le_xNorm (i.2.prop.1 6)).trans i.2.prop.2
  have hp (i : K × MixedUnitDirection) (s : ℝ) : ‖p i s‖ ≤ ‖s‖ := by
    rw [show p i s = s • coordinates 6 i.2.val from rfl, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hv i)
  have hpE (i : K × MixedUnitDirection) (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) :
      p i s ∈ ball (0 : Phase) e := by
    rw [mem_ball,dist_zero_right] at hs ⊢
    exact ((hp i s).trans_lt hs).trans_le hrE
  have hNorm (i : K × MixedUnitDirection) (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) :
      ‖ray i s‖ ≤ L₁*‖s‖ := by
    have h := (hZL i.1).dist_le_mul _ (hpE i s hs) 0 (mem_ball_self he)
    rw [hZ₀,dist_zero_right,dist_zero_right] at h
    rw [show ray i s = (p i s,Z i.1 (p i s)) from rfl, Prod.norm_def, max_le_iff]
    exact ⟨(hp i s).trans (le_mul_of_one_le_left (norm_nonneg _) hLone),
      h.trans (mul_le_mul hLle (hp i s) (norm_nonneg _) hL₁.le)⟩
  have hRayR (i : K × MixedUnitDirection) (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) :
      ray i s ∈ ball 0 R := by
    rw [mem_ball,dist_zero_right]
    exact ((hNorm i s hs).trans_lt (hSmall s hs)).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hSmooth (i : K × MixedUnitDirection) : ContDiffOn ℝ 3 (ray i) (ball 0 r) := by
    have hh : ContDiff ℝ 3 (p i) := contDiff_id.smul contDiff_const
    exact hh.contDiffOn.prodMk ((hZS i.1).comp hh.contDiffOn (hpE i))
  have hY (i : K × MixedUnitDirection) (s : ℝ) :
      SmoothEnergy (A.y i.1+s • i.2.val) :=
    fun n => x_add ((A.lift i.1).2.1 n) (x_smul s (i.2.prop.1 n))
  have hCoord (i : K × MixedUnitDirection) (s : ℝ) :
      coordinates 6 (A.y i.1) + (ray i s).1 = coordinates 6 (A.y i.1+s • i.2.val) := by
    rw [coordinates_add ((A.lift i.1).2.1 6) (x_smul s (i.2.prop.1 6)),
      coordinates_smul s (i.2.prop.1 6)]
  have hAgreement (i : K × MixedUnitDirection) (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) :
      phaseSixAuxiliary (A.a i.1) (ray i s) = A.solve i.1 (A.y i.1 + s • i.2.val) ∧
      Energy.Stationary units (A.y i.1 + s • i.2.val) 0
        (A.solve i.1 (A.y i.1 + s • i.2.val)) := by
    have hs' := ball_subset_ball hrE hs
    have hNear : xNorm 6 (A.y i.1+s • i.2.val-A.y i.1) < e := by
      rw [add_comm (A.y i.1),add_sub_cancel_right,xNorm_smul s (i.2.prop.1 6)]
      rw [mem_ball,Real.dist_eq,sub_zero] at hs'
      exact (mul_le_of_le_one_right (abs_nonneg _) i.2.prop.2).trans_lt hs'
    exact ⟨hSelect i.1 i.2.val i.2.prop.1 i.2.prop.2 s (ball_subset_ball hrE hs),
      (hEndpoint i.1 _ (hY i s) hNear).2.1⟩
  refine ⟨r,hr,ray,⟨hSmooth,?_⟩,fun i s hs => ⟨?_,rfl,hAgreement i s hs⟩⟩
  · let S := (2*C) * (B * L₁^2)
    let T := (2*C) * (B * L₁^3 + 3 * (B * S * L₁))
    let D := max (L₁*r) (max L₁ (max S T))
    refine ⟨D,le_trans (mul_nonneg hL₁.le hr.le) (le_max_left _ _),fun i s hs k hk => ?_⟩
    have hsN := isOpen_ball.mem_nhds hs
    have hA := (hSmooth i).contDiffAt hsN
    obtain ⟨hFirst,hSecondVertical,hThirdVertical⟩ :=
      affine_graph_ray_derivatives isOpen_ball (hZS i.1) (hZL i.1) (hv i) (hpE i s hs)
    have hZero : F i.1 ∘ ray i =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [hsN] with u hu
      obtain ⟨hEq,hStat⟩ := hAgreement i u hu
      apply ((hPhysical i.1).2.2.2 _ (hRayR i u hu) _ (hY i u) (hCoord i u)).mpr
      rw [hEq]
      intro v hv
      obtain ⟨test,rfl⟩ := exists_testAux hv
      exact stationary_compact_weak_zero hStat (hY i u) test hv
    have hCap : ‖ray i s‖ ≤ cap :=
      ((hNorm i s hs).trans_lt (hSmall s hs)).le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨h₂,h₃⟩ := implicit_ray_norm_iteratedDeriv_two_three
      ((hPhysical i.1).1.contDiffAt (isOpen_ball.mem_nhds (hRayR i s hs))) hA hZero
      (hVertical i.1 _ (hRayR i s hs) hCap) (by positivity) hB
      (hBounds i.1 _ (hRayR i s hs) 2 (by decide)) (hBounds i.1 _ (hRayR i s hs) 3 (by decide))
      hFirst hSecondVertical hThirdVertical
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hs,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rw [mem_ball,dist_zero_right] at hs
    have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hkCases with rfl | rfl | rfl | rfl
    · rw [iteratedDeriv_zero]
      exact (hNorm i s (by simpa only [mem_ball,dist_zero_right] using hs)).trans
        ((mul_le_mul_of_nonneg_left hs.le hL₁.le).trans (le_max_left _ _))
    · rw [iteratedDeriv_one]
      exact hFirst.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact h₂.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact h₃.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · rw [mem_ball,dist_zero_right]
    exact ((hNorm i s hs).trans_lt (hSmall s hs)).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

end QG.Scalar.Geometry.Dirichlet
