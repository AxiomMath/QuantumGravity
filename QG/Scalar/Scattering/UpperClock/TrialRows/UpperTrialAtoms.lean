import QG.Scalar.Scattering.UpperClock.Operators.UpperFitSpectral
import Mathlib.Analysis.Real.Cardinality

/-! Non-atom selection for the bounded self-adjoint trial decisions. -/

noncomputable section
open Set Metric TopologicalSpace Function
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {H G : Hilbert}

private theorem distinct_trial_images_orthogonal (A : Op H) (hA : IsSelfAdjoint A)
    (K : H.E →L[ℂ] G.E) {b s t : ℝ} (hst : s ≠ t) {u v : H.E}
    (hu : A u + (s : ℂ) • K.adjoint (K u) = (b : ℂ) • u)
    (hv : A v + (t : ℂ) • K.adjoint (K v) = (b : ℂ) • v) :
    ⟪K u, K v⟫_ℂ = 0 := by
  have hr := congrArg (fun w : H.E => ⟪u, w⟫_ℂ) hv
  have hl := congrArg (fun w : H.E => ⟪w, v⟫_ℂ) hu
  simp only [inner_add_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right] at hr
  simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_inner_left] at hl
  have hAA : ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.isSelfAdjoint_iff'.mp hA]
  rw [hAA] at hl
  have hzero : ((s : ℂ) - t) * ⟪K u, K v⟫_ℂ = 0 := by linear_combination hl - hr
  apply (mul_eq_zero.mp hzero).resolve_left
  exact sub_ne_zero.mpr (fun h => hst (Complex.ofReal_injective h))

private def trialEigenParameters (A : Op H) (K : H.E →L[ℂ] G.E) (b : ℝ) : Set ℝ :=
  {s | ∃ u : H.E, u ≠ 0 ∧ A u + (s : ℂ) • K.adjoint (K u) = (b : ℂ) • u}

/-- A Gram perturbation can give a fixed real eigenvalue at only
countably many real parameters if the unperturbed eigenspace has trivial
intersection with the Gram kernel. -/
theorem trialEigenParameters_countable [SeparableSpace G.E]
    (A : Op H) (hA : IsSelfAdjoint A) (K : H.E →L[ℂ] G.E) (b : ℝ)
    (hker : ∀ u, K u = 0 → A u = (b : ℂ) • u → u = 0) :
    (trialEigenParameters A K b).Countable := by
  classical
  let T := trialEigenParameters A K b
  let u (s : T) := s.property.choose
  have hue (s : T) :
      u s ≠ 0 ∧ A (u s) + (s.val : ℂ) • K.adjoint (K (u s)) = (b : ℂ) • u s :=
    s.property.choose_spec
  have hK (s : T) : K (u s) ≠ 0 := by
    intro h
    apply (hue s).1
    exact hker _ h (by simpa [h] using (hue s).2)
  let v (s : T) : G.E := ((‖K (u s)‖⁻¹ : ℝ) : ℂ) • K (u s)
  have hv (s : T) : ‖v s‖ = 1 := by
    simp only [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hK s))
  have ho {s t : T} (hst : s ≠ t) : ⟪v s, v t⟫_ℂ = 0 := by
    have hne : s.val ≠ t.val := fun h => hst (Subtype.ext h)
    simp only [v, inner_smul_left, inner_smul_right,
      distinct_trial_images_orthogonal A hA K hne (hue s).2 (hue t).2, mul_zero]
  have hb : Pairwise (Disjoint on (fun s : T => ball (v s) (1/2))) := by
    intro s t hst
    change Disjoint (ball (v s) (1/2)) (ball (v t) (1/2))
    rw [Set.disjoint_left]
    intro w hs ht
    have hlt : dist (v s) (v t) < 1 := by
      have h := dist_triangle (v s) w (v t)
      rw [dist_comm (v s) w] at h
      exact h.trans_lt (by linarith [mem_ball.mp hs, mem_ball.mp ht])
    rw [dist_eq_norm] at hlt
    have he : ‖v s - v t‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hv s, hv t, ho hst]
      norm_num
    nlinarith [norm_nonneg (v s - v t)]
  show Countable T
  exact hb.countable_of_isOpen_disjoint (fun _ => isOpen_ball) (fun s =>
    ⟨v s, mem_ball_self (by norm_num)⟩)

/-- Choose one arbitrarily small positive coefficient avoiding every
specified boundary in a countable family of bounded trial decisions. -/
theorem exists_trialPerturbation_noEigen {ι : Type*} [Countable ι] [SeparableSpace G.E]
    (A : ι → Op H) (hA : ∀ i, IsSelfAdjoint (A i))
    (K : ι → H.E →L[ℂ] G.E) (b : ι → ℝ)
    (hker : ∀ i u, K i u = 0 → A i u = (b i : ℂ) • u → u = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (0 : ℝ) ε, ∀ i u,
      A i u + (s : ℂ) • (K i).adjoint (K i u) = (b i : ℂ) • u → u = 0 := by
  let bad := ⋃ i, trialEigenParameters (A i) (K i) (b i)
  have hc : bad.Countable := Set.countable_iUnion fun i =>
    trialEigenParameters_countable (A i) (hA i) (K i) (b i) (hker i)
  have hn : ¬ Ioo (0 : ℝ) ε ⊆ bad := fun hs =>
    hε.not_ge ((Cardinal.Real.Ioo_countable_iff).mp (hc.mono hs))
  obtain ⟨s, hs, hbad⟩ := not_subset.mp hn
  refine ⟨s, hs, fun i u hu => ?_⟩
  by_contra! h
  exact hbad (mem_iUnion.mpr ⟨i, u, h, hu⟩)

end QG.Scalar.Scattering
