import QG.Approximation.Symbols.MetricTests

/-! A bound on one extra weight and derivative makes each required Schwartz coordinate totally bounded. -/

noncomputable section
open Set Filter SchwartzMap
open scoped Topology NNReal ContDiff
namespace QG.Approximation
open ScalarModel

variable {K : Set SpectrumTest} {M : ℝ} {k n : ℕ}

private theorem eval_lipschitz (u : SpectrumTest) {C : ℝ≥0}
    (h : envelope (k+1) (n+1) u ≤ C) :
    LipschitzWith C (iteratedFDeriv ℝ n u) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    (ContDiff.differentiable_iteratedFDeriv (m := n) (n := ∞) (mod_cast ENat.natCast_lt_top n) (u.smooth ⊤))
  intro x
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm,norm_fderiv_iteratedFDeriv]
  apply (norm_iteratedFDeriv_le_seminorm ℝ _ _ _).trans
  exact (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ Space3 ℂ)
    (Finset.mem_Iic.mpr (show (0,n+1) ≤ (k+1,n+1) from ⟨Nat.zero_le _,le_rfl⟩))) u).trans h

private theorem farther (u : SpectrumTest) (h : envelope (k+1) (n+1) u ≤ M) (x : Space3) :
    ‖x‖^(k+1) * ‖iteratedFDeriv ℝ n u x‖ ≤ M :=
  (le_seminorm ℝ _ _ _ _).trans
    ((Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ Space3 ℂ)
      (Finset.mem_Iic.mpr (show (k+1,n) ≤ (k+1,n+1) from ⟨le_rfl,Nat.le_succ _⟩))) u).trans h)

theorem weightedDerivative_tb (hM : 0 < M) (h : ∀ u ∈ K, envelope (k+1) (n+1) u ≤ M) :
    TotallyBounded ((fun u => weightedDerivative u (k,n)) '' K) := by
  classical
  let V := Space3 [×n]→L[ℝ] ℂ
  let : FiniteDimensional ℝ V := finite_derivative_space n
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  refine (Metric.totallyBounded_iff (α := C(OnePoint Space3,V)) (s := (fun u => weightedDerivative u (k,n)) '' K)).mpr ?_
  intro ε hε
  let R := 4*M/ε
  have hR : 0 < R := by unfold R; positivity
  let D := ε/2/R^k
  have hD : 0 < D := by unfold D; positivity
  have tail (f) (hf : f ∈ K) (x : Space3) (hx : R < ‖x‖) :
      ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖ ≤ ε/4 := by
    have ht := farther f (h f hf) x
    rw [pow_succ,mul_right_comm] at ht
    apply le_of_mul_le_mul_right _ (hR.trans hx)
    have hu := (div_lt_iff₀ hε).mp hx
    linarith
  obtain ⟨s,_,hs,hs'⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0:Space3) R).totallyBounded (D/3/M) (by positivity)
  let := hs.fintype
  let F (f : SpectrumTest) (x : s) : V := iteratedFDeriv ℝ n f x.val
  have hf : TotallyBounded (F '' K) := by
    apply tb_function
    intro x
    apply (isCompact_closedBall (0:V) M).totallyBounded.subset
    rintro _ ⟨f,hf,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_iteratedFDeriv_le_seminorm ℝ f n x.val).trans
      ((Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ Space3 ℂ)
        (Finset.mem_Iic.mpr (show (0,n) ≤ (k+1,n+1) from
          ⟨Nat.zero_le _,Nat.le_succ _⟩))) f).trans (h f hf))
  obtain ⟨t,ht,hfin,ht'⟩ := Metric.finite_approx_of_totallyBounded hf (D/3) (by positivity)
  obtain ⟨u,hu,hu',he⟩ := hfin.exists_subset_finite_image_eq ht
  refine ⟨_,hu'.image (fun f => weightedDerivative f (k,n)),?_⟩
  rintro _ ⟨f,hf',rfl⟩
  obtain ⟨y,hy,hfy⟩ := mem_iUnion₂.mp (ht' (mem_image_of_mem F hf'))
  rw [← he] at hy
  obtain ⟨g,hg,rfl⟩ := hy
  refine mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hg,Metric.mem_ball.mpr ?_⟩
  rw [weightedDerivative_dist]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply seminorm_le_bound ℝ k n _ (half_pos hε).le
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑f - ⇑g) x‖ ≤ _
  rw [iteratedFDeriv_sub (f.smooth n) (g.smooth n),Pi.sub_apply]
  rcases le_or_gt ‖x‖ R with hx|hx
  · obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hs' (show x ∈ Metric.closedBall (0:Space3) R by
      simpa only [Metric.mem_closedBall,dist_zero_right]))
    have diff (a) (ha : a ∈ K) :
        dist (iteratedFDeriv ℝ n a x) (iteratedFDeriv ℝ n a z) ≤ D/3 :=
      (eval_lipschitz (C := ⟨M,hM.le⟩) a (h a ha) |>.dist_le_mul _ _).trans
        ((le_div_iff₀' hM).mp (Metric.mem_ball.mp hxz).le)
    have hmid : dist (iteratedFDeriv ℝ n f z) (iteratedFDeriv ℝ n g z) < D/3 :=
      (dist_le_pi_dist (F f) (F g) ⟨z,hz⟩).trans_lt hfy
    rw [← dist_eq_norm]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx k) dist_nonneg).trans
    apply (le_div_iff₀' (pow_pos hR k)).mp
    apply (dist_triangle4 _ (iteratedFDeriv ℝ n f z) (iteratedFDeriv ℝ n g z) _).trans
    rw [dist_comm (iteratedFDeriv ℝ n g z)]
    linarith [diff f hf',diff g (hu hg)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity)).trans ?_
  rw [mul_add]
  linarith [tail f hf' x hx,tail g (hu hg) x hx]

end QG.Approximation
