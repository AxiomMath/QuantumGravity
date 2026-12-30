import QG.Cutoffs.Number

/-! A common compact bound on the adjoint images upgrades the unsubtracted strong resolvent
limit at i. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

variable {H : Hilbert} {ι : Type} {l : Filter ι}

/-- Apply compact-uniform strong convergence to the adjoint of the
difference on the unit sphere. -/
theorem normLimitOfImages {A : ι → Op H} {B : Op H}
    (hb : ∀ i, ‖A i‖ ≤ 1) (h : ∀ v, Tendsto (fun i => A i v) l (𝓝 (B v)))
    {K : Set H.E} (hk : IsCompact K)
    (hi : ∀ᶠ i in l, ∀ x, ‖x‖ = 1 → (A i).adjoint x ∈ K)
    (hc : IsCompactOperator B.adjoint) : Tendsto A l (𝓝 B) := by
  let D := closure (B.adjoint '' Metric.closedBall 0 1)
  let F := fun p : H.E × H.E => p.1 - p.2
  have hu : TendstoUniformlyOn (fun i x => A i x) B l (F '' (K ×ˢ D)) := by
    refine Recognition.compactUniform ((hk.prod (hc.isCompact_closure_image_closedBall 1)).image
      (continuous_fst.sub continuous_snd)) B.continuous.continuousOn fun z _ => ?_
    exact Recognition.movingInput (A := fun p : ι × H.E => A p.1) (fun p => hb p.1)
      (fun v => (h v).comp tendsto_fst) (tendsto_snd.mono_right nhdsWithin_le_nhds)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hi,Metric.tendstoUniformlyOn_iff.mp hu (ε^2/2) (by positivity)] with i hei hui
  let T := A i - B
  have ht : ‖T * star T‖ ≤ ε^2/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hm : T.adjoint x ∈ F '' (K ×ˢ D) := by
      have hm : x ∈ Metric.closedBall (0 : H.E) 1 := by simpa using hx.le
      refine ⟨((A i).adjoint x,B.adjoint x),
        ⟨hei x hx,subset_closure (Set.mem_image_of_mem _ hm)⟩,?_⟩
      rw [show T = A i - B from rfl, map_sub, sub_apply]
    change ‖A i (T.adjoint x) - B (T.adjoint x)‖ ≤ _
    rw [← dist_eq_norm,dist_comm]
    exact (hui _ hm).le
  rw [CStarRing.norm_self_mul_star] at ht
  rw [dist_eq_norm]
  change ‖T‖ < ε
  nlinarith [sq_pos_of_pos hε]

def ControlsNumber (T : PartialOp H) (A : PartialOp H) (C : ℝ) : Prop :=
  ∀ x y, Graph A x y → ∃ v, Graph T x v ∧ ‖v‖ ≤ C * (‖y‖ + ‖x‖)

variable {hbar : ℝ} {g s : ℕ} {A : ι → ScalarModel.Oscillator H hbar g s}
    {B : ScalarModel.Oscillator H hbar g s}

theorem normResolventOfNumber (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (hr : ∀ x, Tendsto (fun i => resolvent (A i) x) l (𝓝 (resolvent B x)))
    (hc : IsCompactOperator (resolvent B)) {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ i in l, ControlsNumber (numberOp hh U 1) (A i).raw C) :
    Tendsto (fun i => resolvent (A i)) l (𝓝 (resolvent B)) := by
  have he := weight_cofinite (a := powerWeight (n := g+s) 1) one_pos 0
    (fun m => (one_mul _).le)
  obtain ⟨R,hR,hi,_,_⟩ := compact_resolvent_diagonal_nonneg (occupationBasis hh U)
    (numberOp_graph hh U 1) he (fun m => (powerWeight_pos _ _).le) one_pos
  have hl := oscillatorInverse B
  refine normLimitOfImages (fun i => rawResolventBound (A i)) hr
    (hR.isCompact_closure_image_closedBall (3*C+1)) ?_
    (hl.compact (hl.adjoint B.selfAdjoint) hc)
  filter_upwards [hb] with i hbi x hx
  let v := (resolvent (A i)).adjoint x
  have hv : ‖v‖ ≤ 1 := by
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [hx, mul_one, LinearIsometryEquiv.norm_map]
    exact rawResolventBound _
  have hg := ((oscillatorInverse (A i)).adjoint (A i).selfAdjoint).graph x
  obtain ⟨y,hy,hy'⟩ := hbi _ _ hg
  have hxy : ‖x + star Complex.I • v‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_star, Complex.norm_I, one_mul, hx]
    linarith
  have hw : ‖y‖ ≤ C * 3 :=
    hy'.trans (mul_le_mul_of_nonneg_left (show ‖x + star Complex.I • v‖ + ‖v‖ ≤ 3 by
      linarith) hC.le)
  refine subset_closure ⟨_, ?_, (hi _ _).mp hy⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_neg, Complex.norm_real, norm_one, one_mul]
  change ‖y‖ + ‖v‖ ≤ _
  linarith

end QG.Cutoffs
