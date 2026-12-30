import QG.Scalar.Geometry.MassVariation.MassRayDirichletEvaluation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Recover strong parameter differentiability from bounded representatives
of successive pointwise jets. -/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def evaluationProjection (S : Submodule ℝ H) : H →L[ℝ] H := by
  letI : CompleteSpace S.topologicalClosure :=
    (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  exact S.topologicalClosure.starProjection

private theorem inner_evaluationProjection (S : Submodule ℝ H) {w : H} (hw : w ∈ S)
    (z : H) : ⟪w, evaluationProjection S z⟫_ℝ = ⟪w, z⟫_ℝ := by
  let _ : CompleteSpace S.topologicalClosure :=
    (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  have hz := S.topologicalClosure.starProjection_inner_eq_zero z w
    (Submodule.le_topologicalClosure S hw)
  rw [inner_sub_left, sub_eq_zero] at hz
  rw [show ⟪w, evaluationProjection S z⟫_ℝ = ⟪evaluationProjection S z, w⟫_ℝ from real_inner_comm _ _,
    show ⟪w, z⟫_ℝ = ⟪z, w⟫_ℝ from real_inner_comm _ _]
  exact hz.symm

private theorem norm_evaluationProjection_le (S : Submodule ℝ H) {z : H} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ w ∈ S, ‖⟪w, z⟫_ℝ‖ ≤ ‖w‖ * C) :
    ‖evaluationProjection S z‖ ≤ C := by
  let T := S.topologicalClosure
  let _ : CompleteSpace T := (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  let v := T.starProjection z
  have hv : v ∈ T := T.starProjection_apply_mem z
  have hclosed : IsClosed {w : H | ‖⟪w, z⟫_ℝ‖ ≤ ‖w‖ * C} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_norm.mul continuous_const)
  have hvb : ‖⟪v, z⟫_ℝ‖ ≤ ‖v‖ * C := closure_minimal h hclosed hv
  have hz := T.starProjection_inner_eq_zero z v hv
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at hz
  change ⟪z, v⟫_ℝ = ‖v‖ ^ 2 at hz
  rw [show ⟪v, z⟫_ℝ = ⟪z, v⟫_ℝ from real_inner_comm _ _, hz,
    Real.norm_of_nonneg (sq_nonneg _), pow_two] at hvb
  change ‖v‖ ≤ C
  rcases (norm_nonneg v).eq_or_lt with he | hp
  · simpa only [← he] using hC
  · exact le_of_mul_le_mul_left hvb hp

private theorem evaluationProjection_increment {I : Set ℝ} (hI : Convex ℝ I)
    (S : Submodule ℝ H) {f g : ℝ → H} {C : ℝ} (hC : 0 ≤ C)
    (hder : ∀ w ∈ S, ∀ t ∈ I,
      HasDerivAt (fun s => ⟪w, f s⟫_ℝ) ⟪w, g t⟫_ℝ t)
    (hb : ∀ t ∈ I, ‖evaluationProjection S (g t)‖ ≤ C)
    {a b : ℝ} (ha : a ∈ I) (hbi : b ∈ I) :
    ‖evaluationProjection S (f b) - evaluationProjection S (f a)‖ ≤ C * ‖b-a‖ := by
  rw [← map_sub]
  apply norm_evaluationProjection_le S (mul_nonneg hC (norm_nonneg _))
  intro w hw
  rw [inner_sub_right]
  have he := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hder w hw t ht).hasDerivWithinAt) (C := ‖w‖ * C) (fun t ht => ?_) ha hbi
  · simpa only [mul_assoc] using he
  · rw [← inner_evaluationProjection S hw]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _))

private theorem evaluationProjection_continuousOn {I : Set ℝ} (hI : Convex ℝ I)
    (S : Submodule ℝ H) {f g : ℝ → H} {C : ℝ} (hC : 0 ≤ C)
    (hder : ∀ w ∈ S, ∀ t ∈ I,
      HasDerivAt (fun s => ⟪w, f s⟫_ℝ) ⟪w, g t⟫_ℝ t)
    (hb : ∀ t ∈ I, ‖g t‖ ≤ C) :
    ContinuousOn (fun t => evaluationProjection S (f t)) I := by
  have hP (z : H) : ‖evaluationProjection S z‖ ≤ ‖z‖ := by
    apply norm_evaluationProjection_le S (norm_nonneg z)
    exact fun w _ => norm_inner_le_norm w z
  have hLip : LipschitzOnWith ⟨C,hC⟩ (fun t => evaluationProjection S (f t)) I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [dist_eq_norm]
    exact evaluationProjection_increment hI S hC hder (fun t ht => (hP _).trans (hb t ht)) hy hx
  exact hLip.continuousOn

private theorem evaluationProjection_hasDerivAt {I : Set ℝ} (hcI : Convex ℝ I) (hoI : IsOpen I)
    (S : Submodule ℝ H) {f g : ℝ → H}
    (hder : ∀ w ∈ S, ∀ t ∈ I,
      HasDerivAt (fun s => ⟪w, f s⟫_ℝ) ⟪w, g t⟫_ℝ t)
    (hg : ContinuousOn (fun t => evaluationProjection S (g t)) I)
    {a : ℝ} (ha : a ∈ I) :
    HasDerivAt (fun t => evaluationProjection S (f t)) (evaluationProjection S (g a)) a := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hga := (hg a ha).continuousAt (hoI.mem_nhds ha)
  have hn : ∀ᶠ t in 𝓝 a, ‖evaluationProjection S (g t) - evaluationProjection S (g a)‖ < ε := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hga.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.mp hn
  let U := I ∩ Metric.ball a ρ
  have hU : U ∈ 𝓝 a := inter_mem (hoI.mem_nhds ha) (Metric.ball_mem_nhds _ hρ)
  have haU : a ∈ U := ⟨ha, Metric.mem_ball_self hρ⟩
  let F (t : ℝ) := f t - (t-a) • g a
  let G (t : ℝ) := g t - g a
  have hDG (w : H) (hw : w ∈ S) (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (fun u => ⟪w, F u⟫_ℝ) ⟪w, G t⟫_ℝ t := by
    have h := (hder w hw t ht.1).sub (((hasDerivAt_id' t).sub_const a).mul_const ⟪w, g a⟫_ℝ)
    change HasDerivAt (fun u => ⟪w, f u⟫_ℝ - (u-a) * ⟪w, g a⟫_ℝ)
      (⟪w, g t⟫_ℝ - 1 * ⟪w, g a⟫_ℝ) t at h
    simpa only [F, G, inner_sub_right, real_inner_smul_right, one_mul] using h
  have hb (t : ℝ) (ht : t ∈ U) : ‖evaluationProjection S (G t)‖ ≤ ε := by
    change ‖evaluationProjection S (g t - g a)‖ ≤ ε
    rw [map_sub]
    exact (hnear ht.2).le
  filter_upwards [hU] with t ht
  have he := evaluationProjection_increment (hcI.inter (convex_ball a ρ)) S hε.le hDG hb haU ht
  simpa only [F, sub_self, zero_smul, sub_zero, map_sub, map_smul, sub_right_comm] using he

private theorem span_evaluations_hasDerivAt {X : Type*} (D : X → H →L[ℝ] ℝ)
    {f g : ℝ → H} {t : ℝ}
    (h : ∀ x, HasDerivAt (fun u => D x (f u)) (D x (g t)) t) :
    ∀ w ∈ Submodule.span ℝ (Set.range (fun x => (InnerProductSpace.toDual ℝ H).symm (D x))),
      HasDerivAt (fun u => ⟪w, f u⟫_ℝ) ⟪w, g t⟫_ℝ t := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, rfl⟩ := hw
    simpa only [InnerProductSpace.toDual_symm_apply] using h x
  | zero => simpa only [inner_zero_left] using (hasDerivAt_const t (0 : ℝ))
  | add w v _ _ hw hv =>
    have hsum := hw.add hv
    change HasDerivAt (fun u => ⟪w, f u⟫_ℝ + ⟪v, f u⟫_ℝ)
      (⟪w, g t⟫_ℝ + ⟪v, g t⟫_ℝ) t at hsum
    simpa only [inner_add_left] using hsum
  | smul a w _ hw => simpa only [real_inner_smul_left] using hw.const_mul a

private theorem evaluationProjection_contDiffOn {I : Set ℝ} (hcI : Convex ℝ I)
    (hoI : IsOpen I) (S : Submodule ℝ H) (n : ℕ) {Z : ℕ → ℝ → H} {C : ℕ → ℝ}
    (hC : ∀ k ≤ n, 0 ≤ C (k+1))
    (hb : ∀ k ≤ n, ∀ t ∈ I, ‖Z (k+1) t‖ ≤ C (k+1))
    (hder : ∀ k ≤ n, ∀ w ∈ S, ∀ t ∈ I,
      HasDerivAt (fun s => ⟪w, Z k s⟫_ℝ) ⟪w, Z (k+1) t⟫_ℝ t) :
    ContDiffOn ℝ n (fun t => evaluationProjection S (Z 0 t)) I := by
  induction n generalizing Z C with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact evaluationProjection_continuousOn hcI S (hC 0 le_rfl) (hder 0 le_rfl) (hb 0 le_rfl)
  | succ n ih =>
    have hg : ContDiffOn ℝ n (fun t => evaluationProjection S (Z 1 t)) I :=
      ih (Z := fun k => Z (k+1)) (C := fun k => C (k+1))
        (fun k hk => hC (k+1) (Nat.succ_le_succ hk))
        (fun k hk => hb (k+1) (Nat.succ_le_succ hk))
        (fun k hk => hder (k+1) (Nat.succ_le_succ hk))
    have hd (t : ℝ) (ht : t ∈ I) :
        HasDerivAt (fun s => evaluationProjection S (Z 0 s)) (evaluationProjection S (Z 1 t)) t :=
      evaluationProjection_hasDerivAt hcI hoI S (hder 0 (Nat.zero_le _)) hg.continuousOn ht
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hoI]
    exact ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp,
      hg.congr (fun t ht => (hd t ht).deriv)⟩

/-- Uniformly bounded Hilbert representatives of successive observed
derivatives supply a strongly differentiable representative curve.
Projection onto the closed span of the evaluation functionals preserves all
evaluations, so no injectivity of the evaluation family is required. -/
theorem contDiffOn_representative_of_bounded_jets {X : Type*} (D : X → H →L[ℝ] ℝ)
    {I : Set ℝ} (hcI : Convex ℝ I) (hoI : IsOpen I) (n : ℕ)
    {Z : ℕ → ℝ → H} {C : ℕ → ℝ}
    (hC : ∀ k ≤ n, 0 ≤ C (k+1))
    (hb : ∀ k ≤ n, ∀ t ∈ I, ‖Z (k+1) t‖ ≤ C (k+1))
    (hder : ∀ k ≤ n, ∀ x, ∀ t ∈ I,
      HasDerivAt (fun s => D x (Z k s)) (D x (Z (k+1) t)) t) :
    ∃ F : ℝ → H, ContDiffOn ℝ n F I ∧ ∀ t x, D x (F t) = D x (Z 0 t) := by
  let S : Submodule ℝ H := Submodule.span ℝ
    (Set.range (fun x => (InnerProductSpace.toDual ℝ H).symm (D x)))
  refine ⟨fun t => evaluationProjection S (Z 0 t),
    evaluationProjection_contDiffOn hcI hoI S n hC hb ?_, fun t x => ?_⟩
  · intro k hk w hw t ht
    exact span_evaluations_hasDerivAt D (fun x => hder k hk x t ht) w hw
  · have hm : (InnerProductSpace.toDual ℝ H).symm (D x) ∈ S :=
      Submodule.subset_span (Set.mem_range_self (f :=
      fun x => (InnerProductSpace.toDual ℝ H).symm (D x)) x)
    simpa only [InnerProductSpace.toDual_symm_apply] using
      inner_evaluationProjection S hm (Z 0 t)

end Hilbert

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

/-- For the actual selected chart, uniform order-six representatives of
the pointwise time jets through order five give joint (C^4) in space and
ray parameter. No norm continuity of the representatives is assumed. -/
theorem onBranch_joint_auxiliary_ray_of_bounded_representatives
    {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) {I : Set ℝ} (hoI : IsOpen I) (hcI : Convex ℝ I)
    (hnear : ∀ t ∈ I, xNorm 6 (y + t • v - y) < d) (q : AuxiliarySlot)
    (hrep : ∀ k ≤ 5, ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∃ p : ScalarCompletion 6,
      ‖p‖ ≤ C ∧ ∀ x, dirichletValue 4 p x =
        auxiliarySlot (parameterJetAux (fun s => solve (y + s • v)) k t) q x) :
    ContDiffOn ℝ 4 (fun p : ℝ × Space3 => auxiliarySlot (solve (y + p.1 • v)) q p.2)
      (I ×ˢ (univ : Set Space3)) := by
  classical
  let f (t : ℝ) (x : Space3) := auxiliarySlot (solve (y + t • v)) q x
  choose C hC hrep using hrep
  let K (k : ℕ) := if hk : k ≤ 5 then C k hk else 0
  let Z (k : ℕ) (t : ℝ) : ScalarCompletion 6 := if hh : k ≤ 5 ∧ t ∈ I
    then (hrep k hh.1 t hh.2).choose else 0
  have hz (k : ℕ) (hk : k ≤ 5) (t : ℝ) (ht : t ∈ I) :
      ‖Z k t‖ ≤ K k ∧ ∀ x, dirichletValue 4 (Z k t) x = iteratedDeriv k (f · x) t := by
    simpa only [Z, K, dite_eq_left (And.intro hk ht), dite_eq_left hk, parameterJetAux_apply]
      using (hrep k hk t ht).choose_spec
  let D (x : Space3) : ScalarCompletion 6 →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ x ∘L dirichletValue 4
  have hj (k : ℕ) (hk : k ≤ 4) (x : Space3) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s => D x (Z k s)) (D x (Z (k+1) t)) t := by
    have hd := onBranch_aux_value_contDiffAt hbranch hy hv (hnear t ht) q x (k+1)
    have hv' := hd.differentiableAt_iteratedFDeriv (m := k)
      (show (k : ℕ∞ω) < ((k+1 : ℕ) : ℕ∞ω) by exact_mod_cast Nat.lt_succ_self k)
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k (f · x)) t := E.differentiableAt.comp t hv'
    have h := hdiff.hasDerivAt
    rw [← iteratedDeriv_succ] at h
    have hval : D x (Z (k+1) t) = iteratedDeriv (k+1) (f · x) t :=
      (hz (k+1) (by omega) t ht).2 x
    rw [hval]
    have hI : ∀ᶠ u in 𝓝 t, u ∈ I := hoI.mem_nhds ht
    exact h.congr_of_eventuallyEq (hI.mono fun u hu => (hz k (by omega) u hu).2 x)
  obtain ⟨F, hF, hE⟩ := contDiffOn_representative_of_bounded_jets D hcI hoI 4 (Z := Z) (C := K)
    (fun k hk => by simp only [K, dite_eq_left (show k+1 ≤ 5 by omega)]; apply hC)
    (fun k hk t ht => (hz (k+1) (by omega) t ht).1) hj
  apply (dirichletValue_contDiffOn_time_space 4 hoI le_rfl hF).congr
  intro p hp
  have h := (hE p.1 p.2).trans ((hz 0 (by decide) p.1 hp.1).2 p.2)
  exact (show dirichletValue 4 (F p.1) p.2 = f p.1 p.2 from h).symm


end QG.Scalar.Geometry.Dirichlet
