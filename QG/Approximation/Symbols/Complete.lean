import QG.Approximation.Symbols.Separable
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! The compactified weighted derivative embedding has closed image. This supplies completeness for the countably many interpolation tests in the original Schwartz topology. -/

noncomputable section
open Filter Topology TopologicalSpace
open scoped ContDiff Topology
namespace QG.Approximation
open ScalarModel

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E]

abbrev JetSpace (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ∀ i : ℕ × ℕ, C(OnePoint E, E [×i.2]→L[ℝ] F)

theorem limit_derivatives {u : ℕ → SchwartzMap E F} {J : JetSpace E F}
    (ht : Tendsto (fun i => weightedDerivative (u i)) atTop (𝓝 J)) :
    ∃ f : E → F, ContDiff ℝ ∞ f ∧ ∀ n, iteratedFDeriv ℝ n f = fun x : E => J (0,n) x := by
  let A (n : ℕ) : E → E [×n]→L[ℝ] F := fun x => J (0,n) x
  have ha (n : ℕ) : TendstoUniformly (fun i => iteratedFDeriv ℝ n (u i)) (A n) atTop := by
    have h := (ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (tendsto_pi_nhds.mp ht (0,n))).comp OnePoint.some
    change TendstoUniformly (fun i x => ‖x‖^0 • iteratedFDeriv ℝ n (u i) x) (A n) atTop at h
    simpa only [pow_zero,one_smul] using h
  let D (n : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
  have hd (n : ℕ) (x : E) : HasFDerivAt (A n) (D n (A (n+1) x)) x := by
    refine hasFDerivAt_of_tendstoUniformly
      ((D n).isometry.uniformContinuous.comp_tendstoUniformly (ha (n+1))) ?_
      (fun x => (ha n).tendsto_at x) x
    intro i y
    have he := ((u i).smooth'.differentiable_iteratedFDeriv
      (mod_cast ENat.natCast_lt_top n) y).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at he
    exact he
  let f := (continuousMultilinearCurryFin0 ℝ E F) ∘ A 0
  have hf (n : ℕ) : iteratedFDeriv ℝ n f = A n := by
    induction n with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      exact funext fun x => (continuousMultilinearCurryFin0 ℝ E F).symm_apply_apply _
    | succ n ih =>
      funext x
      rw [iteratedFDeriv_succ_eq_comp_left,ih,Function.comp_apply,(hd n x).fderiv]
      exact (D n).symm_apply_apply _
  refine ⟨f,contDiff_iff_continuous_differentiable.mpr ⟨?_,?_⟩,hf⟩
  · intro n _
    rw [hf]
    exact continuous_iff_continuousAt.mpr fun x => (hd n x).continuousAt
  intro n _
  rw [hf]
  exact fun x => (hd n x).differentiableAt

theorem weightedDerivative_closed :
    IsClosedEmbedding (weightedDerivative (E := E) (F := F)) := by
  refine ⟨weightedDerivative_inducing.isEmbedding,isClosed_of_closure_subset ?_⟩
  intro J hJ
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hJ
  choose u hu using hv
  rw [← show (fun i => weightedDerivative (u i)) = v from funext hu] at ht
  have hlim (k n : ℕ) (x : OnePoint E) := (ContinuousMap.tendsto_iff_tendstoUniformly.mp
    (tendsto_pi_nhds.mp ht (k,n))).tendsto_at x
  obtain ⟨f,hs,hf⟩ := limit_derivatives ht
  have he (k n : ℕ) (x : E) : ‖x‖^k • iteratedFDeriv ℝ n f x = J (k,n) x := by
    have ht' := hlim 0 n x
    change Tendsto (fun i => ‖x‖^0 • iteratedFDeriv ℝ n (u i) x) _ _ at ht'
    simp only [pow_zero,one_smul] at ht'
    rw [hf]
    exact tendsto_nhds_unique (ht'.const_smul (‖x‖^k)) (hlim k n x)
  have hd (k n : ℕ) : ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
    refine ⟨‖J (k,n)‖,fun x => ?_⟩
    have hb := ContinuousMap.norm_coe_le_norm (J (k,n)) (x : OnePoint E)
    rwa [← he, norm_smul, Real.norm_of_nonneg (by positivity)] at hb
  refine ⟨⟨f,hs,hd⟩,?_⟩
  funext ⟨k,n⟩
  apply ContinuousMap.ext
  rw [OnePoint.forall]
  exact ⟨tendsto_nhds_unique tendsto_const_nhds (hlim k n OnePoint.infty),he k n⟩

theorem schwartz_complete [CompleteSpace F] :
    IsCompletelyMetrizableSpace (SchwartzMap E F) := by
  have h (i : ℕ × ℕ) : IsCompletelyMetrizableSpace C(OnePoint E, E [×i.2]→L[ℝ] F) :=
    inferInstance
  have : IsCompletelyMetrizableSpace (JetSpace E F) :=
    IsCompletelyMetrizableSpace.pi_countable
      (X := fun i : ℕ × ℕ => C(OnePoint E, E [×i.2]→L[ℝ] F))
  exact weightedDerivative_closed.IsCompletelyMetrizableSpace

end QG.Approximation
