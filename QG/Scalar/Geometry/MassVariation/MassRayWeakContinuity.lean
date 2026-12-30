import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The selected ray has weakly continuous bounded Dirichlet representatives
without regularity assumptions on the higher time jets. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry
open private evaluationProjection inner_evaluationProjection norm_evaluationProjection_le from
  QG.Scalar.Geometry.MassVariation.MassRayRepresentativeCalculus
open private onBranch_full_spatial_jet_bound from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

private theorem weakly_continuous_evaluationProjection
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : Set ℝ} {f : ℝ → H} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t ∈ I, ‖f t‖ ≤ M) (D : X → H →L[ℝ] ℝ)
    (hc : ∀ x, ContinuousOn (fun t => D x (f t)) I) :
    let S := Submodule.span ℝ (Set.range fun x => (InnerProductSpace.toDual ℝ H).symm (D x))
    let g := fun t => evaluationProjection S (f t)
    (∀ t ∈ I, ‖g t‖ ≤ M) ∧
    (∀ w : H, ContinuousOn (fun t => ⟪w, g t⟫_ℝ) I) ∧
      (∀ x t, D x (g t) = D x (f t)) := by
  let V := fun x => (InnerProductSpace.toDual ℝ H).symm (D x)
  let S := Submodule.span ℝ (Set.range V)
  have hV (x : X) (z : H) : ⟪V x, z⟫_ℝ = D x z :=
    congrArg (fun F : StrongDual ℝ H => F z) ((InnerProductSpace.toDual ℝ H).apply_symm_apply (D x))
  have hS (z : H) (hz : z ∈ S) : ContinuousOn (fun t => ⟪z, f t⟫_ℝ) I := by
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      simpa only [hV] using hc x
    | zero => simp only [inner_zero_left]; exact continuousOn_const
    | add v w _ _ hv hw =>
      exact (hv.add hw).congr (fun t _ => (inner_add_left v w (f t)))
    | smul r v _ hv =>
      exact (continuousOn_const.mul hv).congr (fun t _ => (inner_smul_left v (f t) r))
  have hclosure (z : H) (hz : z ∈ S.topologicalClosure) :
      ContinuousOn (fun t => ⟪z, f t⟫_ℝ) I := by
    apply continuousOn_of_uniform_approx_of_continuousOn
    intro U hU
    obtain ⟨ε, hε, hU'⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨w, hw, hclose⟩ := Metric.mem_closure_iff.mp hz (ε / (M + 1))
      (div_pos hε (by positivity))
    refine ⟨fun t => ⟪w, f t⟫_ℝ, hS w hw, fun t ht => ?_⟩
    apply hU'
    change dist ⟪z, f t⟫_ℝ ⟪w, f t⟫_ℝ < ε
    rw [dist_comm, Real.dist_eq, ← inner_sub_left, ← Real.norm_eq_abs]
    have hwn : ‖w - z‖ < ε / (M + 1) := by
      rw [← dist_eq_norm, dist_comm]
      exact hclose
    have hFn : ‖f t‖ ≤ M + 1 := (hb t ht).trans (by linarith)
    calc
      _ ≤ ‖w-z‖ * ‖f t‖ := norm_inner_le_norm _ _
      _ ≤ ‖w-z‖ * (M + 1) := mul_le_mul_of_nonneg_left hFn (norm_nonneg _)
      _ < ε := (lt_div_iff₀ (by positivity)).mp hwn
  refine ⟨fun t ht => ?_, fun z => ?_, fun x t => ?_⟩
  · apply norm_evaluationProjection_le S hM
    intro w _
    exact (norm_inner_le_norm w (f t)).trans (mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg w))
  · let T := S.topologicalClosure
    let _ : CompleteSpace T := (Submodule.isClosed_topologicalClosure S).completeSpace_coe
    have he (t : ℝ) : ⟪z, evaluationProjection S (f t)⟫_ℝ = ⟪T.starProjection z, f t⟫_ℝ := by
      exact (T.inner_starProjection_left_eq_right z (f t)).symm
    change ContinuousOn (fun t => ⟪z, evaluationProjection S (f t)⟫_ℝ) I
    simp only [he]
    exact hclosure (T.starProjection z) (T.starProjection_apply_mem z)
  · rw [← hV, ← hV]
    exact inner_evaluationProjection S (Submodule.subset_span (Set.mem_range_self x)) (f t)

open QG.ScalarModel.BH QG.Approximation QG.Canonical

/-- The zeroth selected ray has an order-six representative in each
auxiliary slot. Every continuous linear functional on that representative
is continuous in the signed ray date. -/
theorem onBranch_weakly_continuous_auxiliary_ray_bounded {y v : Amp} {a : Aux} {d : ℝ}
    {B : ℕ → ℝ} {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {I : Set ℝ} (hnear : ∀ t ∈ I, xNorm 6 (y + t • v - y) < d) (q : AuxiliarySlot) :
    ∃ M ≥ (0 : ℝ), ∃ u : ℝ → ScalarCompletion 6,
      (∀ t ∈ I, ‖u t‖ ≤ M) ∧
      (∀ ℓ : ScalarCompletion 6 →L[ℝ] ℝ, ContinuousOn (fun t => ℓ (u t)) I) ∧
      ∀ t ∈ I, ∀ x, dirichletValue 4 (u t) x = auxiliarySlot (solve (y + t • v)) q x := by
  classical
  let F (t : ℝ) := auxiliarySlot (solve (y + t • v)) q
  let C := max (B 0) 0
  let M := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * C
  have hC : 0 ≤ C := le_max_right _ _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hrep (t : ℝ) (ht : t ∈ I) : ∃ u : ScalarCompletion 6, ‖u‖ ≤ M ∧ ∀ x, dirichletValue 4 u x = F t x := by
    have hs := (hbranch.2 _ (fun m => x_add (hy m) (x_smul t (hv m))) (hnear t ht)).1
    have hm := auxiliarySlot_mem (solve (y + t • v)) q
    have he : auxiliarySlot (parameterJetAux (fun s => solve (y + s • v)) 0 t) q = F t :=
      funext fun x => by simp only [F, parameterJetAux_apply, iteratedDeriv_zero]
    exact exists_dirichletValue_of_spatial_jets 4 (F t) (hs.regular _ hm).1
      (hs.dirichlet _ hm) hC (fun w hw hw' => he ▸
        onBranch_full_spatial_jet_bound hbranch hy hv hn (hnear t ht) 0 q hw hw')
  let f (t : ℝ) : ScalarCompletion 6 := if ht : t ∈ I then (hrep t ht).choose else 0
  have hf_norm (t : ℝ) (ht : t ∈ I) : ‖f t‖ ≤ M := by
    simpa only [f, dite_eq_left ht] using (hrep t ht).choose_spec.1
  have hf_val (t : ℝ) (ht : t ∈ I) (x : Space3) : dirichletValue 4 (f t) x = F t x := by
    simpa only [f, dite_eq_left ht] using (hrep t ht).choose_spec.2 x
  let D (x : Space3) : ScalarCompletion 6 →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x ∘L dirichletValue 4
  have hcont (x : Space3) : ContinuousOn (fun t => D x (f t)) I := by
    apply ContinuousOn.congr (f := fun t => F t x)
    · exact fun t ht =>
        (onBranch_aux_value_contDiffAt hbranch hy hv (hnear t ht) q x 0).continuousAt.continuousWithinAt
    · exact fun t ht => hf_val t ht x
  obtain ⟨hNorm, hg, hge⟩ := weakly_continuous_evaluationProjection (f := f) hM hf_norm D hcont
  let V := fun x => (InnerProductSpace.toDual ℝ (ScalarCompletion 6)).symm (D x)
  let S := Submodule.span ℝ (Set.range V)
  let u := fun t => evaluationProjection S (f t)
  refine ⟨M, hM, u, hNorm, fun ℓ => ?_, fun t ht x => ?_⟩
  · let w := (InnerProductSpace.toDual ℝ (ScalarCompletion 6)).symm ℓ
    have he (t : ℝ) : ⟪w, u t⟫_ℝ = ℓ (u t) :=
      congrArg (fun F : StrongDual ℝ (ScalarCompletion 6) => F (u t))
        ((InnerProductSpace.toDual ℝ (ScalarCompletion 6)).apply_symm_apply ℓ)
    have hh : ContinuousOn (fun t => ⟪w, u t⟫_ℝ) I := hg w
    simpa only [he] using hh
  · exact (hge x t).trans (hf_val t ht x)

/-- Every continuous linear reading of the exact selected auxiliary ray
is continuous on its chart interval. -/
theorem onBranch_weakly_continuous_auxiliary_ray {y v : Amp} {a : Aux} {d : ℝ}
    {B : ℕ → ℝ} {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {I : Set ℝ} (hnear : ∀ t ∈ I, xNorm 6 (y + t • v - y) < d) (q : AuxiliarySlot) :
    ∃ u : ℝ → ScalarCompletion 6,
      (∀ ℓ : ScalarCompletion 6 →L[ℝ] ℝ, ContinuousOn (fun t => ℓ (u t)) I) ∧
      ∀ t ∈ I, ∀ x, dirichletValue 4 (u t) x = auxiliarySlot (solve (y + t • v)) q x := by
  obtain ⟨_, _, u, _, hWeak, hRep⟩ :=
    onBranch_weakly_continuous_auxiliary_ray_bounded hbranch hy hv hn hnear q
  exact ⟨u, hWeak, hRep⟩

end QG.Scalar.Geometry.Dirichlet
