import QG.Scalar.Fields.Reconstruction.StrongSourceODE

/-! Endpoint transport for a bounded, strongly continuous real linear ODE. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Dynamics.Radiation

open Fields

set_option autoImplicit false

/-- The solution map between the endpoints of a signed interval is a continuous
linear equivalence. The trajectory has ordinary derivatives at both endpoints. -/
theorem broad_tangent_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : ℝ → E →L[ℝ] E) (t : ℝ)
    (hc : ∀ u, ContinuousOn (fun s => A s u) (uIcc 0 t)) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ s ∈ uIcc 0 t, ‖A s‖ ≤ M) :
    ∃ T : E ≃L[ℝ] E, ∀ u, ∃ f : ℝ → E, f 0 = u ∧ f t = T u ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt f (A s (f s)) s := by
  let l := min 0 t
  let r := max 0 t
  have hlr : l ≤ r := min_le_max
  let p := projIcc l r hlr
  let B (s : ℝ) := A (p s)
  let C : ℝ≥0 := ⟨M, hM⟩
  have hBc (u : E) : Continuous (fun s => B s u) :=
    (continuousOn_iff_continuous_domRestrict.mp (hc u)).comp continuous_projIcc
  have hB (s : ℝ) : ‖B s‖ ≤ C := hA (p s) (p s).property
  choose forward hForward hForward' hBound using fun u =>
    boundedLinearODE_on_Icc B (fun _ => (0 : E)) hlr u C 0 hBc continuous_const hB
      (fun _ => by simp)
  have hForwardDer (u : E) (s : ℝ) (hs : s ∈ Icc l r) :
      HasDerivAt (forward u) (A s (forward u s)) s := by
    simpa only [B, p, projIcc_of_mem hlr hs, add_zero] using hForward' u s hs
  have hBackward (u : E) : ∃ g : ℝ → E, g r = u ∧
      ∀ s ∈ Icc l r, HasDerivAt g (A s (g s)) s := by
    have hRevC (u : E) : Continuous (fun s : ℝ => (-B (-s)) u) :=
      ((hBc u).comp continuous_neg).neg
    have hRevB (s : ℝ) : ‖-B (-s)‖ ≤ C := by simpa only [norm_neg] using hB (-s)
    obtain ⟨v, hv, hv', _⟩ := boundedLinearODE_on_Icc (fun s => -B (-s))
      (fun _ => (0 : E)) (neg_le_neg hlr) u C 0 hRevC continuous_const hRevB (fun _ => by simp)
    refine ⟨fun s => v (-s), hv, fun s hs => ?_⟩
    have hn : -s ∈ Icc (-r) (-l) := ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
    simpa only [Function.comp_def, add_zero, neg_neg, neg_apply, neg_smul, one_smul,
      B, p, projIcc_of_mem hlr hs] using (hv' (-s) hn).scomp s (hasDerivAt_neg' s)
  choose backward hBackward₀ hBackwardDer using hBackward
  have hLip (s : ℝ) (hs : s ∈ Icc l r) : LipschitzOnWith C (fun u => A s u) univ :=
    ((A s).lipschitzWith.weaken (hA s hs)).lipschitzOnWith
  have hUniqueLeft {f g : ℝ → E}
      (hf : ∀ s ∈ Icc l r, HasDerivAt f (A s (f s)) s)
      (hg : ∀ s ∈ Icc l r, HasDerivAt g (A s (g s)) s)
      (hfg : f l = g l) : EqOn f g (Icc l r) :=
    ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun s hs => hLip s (Ico_subset_Icc_self hs))
      (HasDerivAt.continuousOn hf)
      (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (HasDerivAt.continuousOn hg)
      (fun s hs => (hg s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _) hfg
  have hUniqueRight {f g : ℝ → E}
      (hf : ∀ s ∈ Icc l r, HasDerivAt f (A s (f s)) s)
      (hg : ∀ s ∈ Icc l r, HasDerivAt g (A s (g s)) s)
      (hfg : f r = g r) : EqOn f g (Icc l r) :=
    ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun s hs => hLip s (Ioc_subset_Icc_self hs))
      (HasDerivAt.continuousOn hf)
      (fun s hs => (hf s (Ioc_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (HasDerivAt.continuousOn hg)
      (fun s hs => (hg s (Ioc_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _) hfg
  have hl : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have hr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  let F : E →ₗ[ℝ] E :=
    { toFun := fun u => forward u r
      map_add' := fun u v => hUniqueLeft (g := forward u + forward v) (hForwardDer (u + v))
        (fun s hs => by
          simpa only [Pi.add_apply, map_add] using (hForwardDer u s hs).add (hForwardDer v s hs))
        (by simp only [Pi.add_apply, hForward]) hr
      map_smul' := fun z u => hUniqueLeft (g := z • forward u) (hForwardDer (z • u))
        (fun s hs => by
          simpa only [Pi.smul_apply, map_smul] using (hForwardDer u s hs).const_smul z)
        (by simp only [Pi.smul_apply, hForward]) hr }
  let Fc : E →L[ℝ] E := F.mkContinuous (Real.exp (M * (r - l))) fun u => by
    change ‖forward u r‖ ≤ Real.exp (M * (r - l)) * ‖u‖
    have hG : ‖forward u r‖ ≤ gronwallBound ‖u‖ M 0 (r - l) := hBound u r hr
    simpa only [gronwallBound_ε0, mul_comm ‖u‖] using hG
  have hInverse (u : E) : Fc (backward u l) = u := by
    change forward (backward u l) r = u
    exact (hUniqueLeft (hForwardDer _) (hBackwardDer u) (hForward _) hr).trans (hBackward₀ u)
  have hInj : Function.Injective Fc := by
    intro u v huv
    change forward u r = forward v r at huv
    simpa only [hForward] using hUniqueRight (hForwardDer u) (hForwardDer v) huv hl
  let T := ContinuousLinearEquiv.ofBijective Fc (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr fun u => ⟨backward u l, hInverse u⟩)
  by_cases ht : 0 ≤ t
  · have hL : l = 0 := min_eq_left ht
    have hR : r = t := max_eq_right ht
    refine ⟨T, fun u => ⟨forward u, ?_, ?_, hForwardDer u⟩⟩
    · simpa only [hL] using hForward u
    · change forward u t = forward u r
      rw [hR]
  · have hL : l = t := min_eq_right (le_of_not_ge ht)
    have hR : r = 0 := max_eq_left (le_of_not_ge ht)
    refine ⟨T.symm, fun u => ⟨backward u, ?_, ?_, hBackwardDer u⟩⟩
    · simpa only [hR] using hBackward₀ u
    · rw [← hL]
      apply T.injective
      rw [T.apply_symm_apply]
      exact hInverse u

end QG.Scalar.Dynamics.Radiation
