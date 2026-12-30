import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentODE

/-! Uniform amplitude control along a signed tangent trajectory. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Fields

open QG.Scalar.Geometry (amplitudeSpace)
open QG.Scalar.Dynamics.Radiation (broad_tangent_ode)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- A uniform operator norm bound on the endpoint map for every prefix
bounds each solution throughout the signed interval. -/
theorem high_tangent_prefix
    {K : ℝ → amplitudeSpace →L[ℝ] amplitudeSpace} {t M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ s ∈ uIcc 0 t, ‖K s‖ ≤ M)
    (hCont : ∀ u, ContinuousOn (fun s => K s u) (uIcc 0 t))
    (hT : ∀ r ∈ uIcc 0 t, ∀ T : amplitudeSpace ≃L[ℝ] amplitudeSpace,
      (∀ u, ∃ v : ℝ → amplitudeSpace, v 0 = u ∧ v r = T u ∧
        ∀ s ∈ uIcc 0 r, HasDerivAt v (K s (v s)) s) →
      ‖T.toContinuousLinearMap‖ ≤ 2)
    {v : ℝ → amplitudeSpace} (hv : ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s)
    (r : ℝ) (hr : r ∈ uIcc 0 t) : ‖v r‖ ≤ 2 * ‖v 0‖ := by
  have hSub : uIcc 0 r ⊆ uIcc 0 t := uIcc_subset_uIcc_left hr
  obtain ⟨T, hSol⟩ := broad_tangent_ode K r
    (fun u => (hCont u).mono hSub) hM (fun s hs => hBound s (hSub hs))
  obtain ⟨w, hw₀, hwr, hw⟩ := hSol (v 0)
  have hv' (s : ℝ) (hs : s ∈ uIcc 0 r) : HasDerivAt v (K s (v s)) s := hv s (hSub hs)
  let C : ℝ≥0 := ⟨M, hM⟩
  have hLip (s : ℝ) (hs : s ∈ uIcc 0 r) :
      LipschitzOnWith C (fun u => K s u) univ :=
    ((K s).lipschitzWith.weaken (hBound s (hSub hs))).lipschitzOnWith
  have hAgree : v r = w r := by
    rcases le_total 0 r with h | h
    · rw [uIcc_of_le h] at hv' hw hLip
      exact ODE_solution_unique_of_mem_Icc_right (v := fun s u => K s u)
        (f := v) (g := w) (s := fun _ => (univ : Set amplitudeSpace))
        (fun s hs => hLip s (Ico_subset_Icc_self hs)) (HasDerivAt.continuousOn hv')
        (fun s hs => (hv' s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (HasDerivAt.continuousOn hw)
        (fun s hs => (hw s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
        hw₀.symm ⟨h, le_rfl⟩
    · rw [uIcc_of_ge h] at hv' hw hLip
      exact ODE_solution_unique_of_mem_Icc_left (v := fun s u => K s u)
        (f := v) (g := w) (s := fun _ => (univ : Set amplitudeSpace))
        (fun s hs => hLip s (Ioc_subset_Icc_self hs)) (HasDerivAt.continuousOn hv')
        (fun s hs => (hv' s (Ioc_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (HasDerivAt.continuousOn hw)
        (fun s hs => (hw s (Ioc_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
        hw₀.symm ⟨le_rfl, h⟩
  rw [hAgree, hwr]
  exact (T.toContinuousLinearMap.le_opNorm (v 0)).trans
    (mul_le_mul_of_nonneg_right (hT r hr T hSol) (norm_nonneg _))

end QG.Scalar.Fields
