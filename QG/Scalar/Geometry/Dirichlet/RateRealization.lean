import QG.Scalar.Geometry.Dirichlet.RateProduct

/-! The actual pointwise and a.e. representatives of the multiplier action. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel QG.Approximation

set_option synthInstance.maxSize 2048

def scalarValue (x : Space3) : ScalarCompletion 2 →L[ℝ] ℝ :=
  BoundedContinuousFunction.evalCLM ℝ x ∘L scalarDerivativeBCF [] (by simp)

def rateValue : Rate →L[ℝ] RealL2 := rateDerivativeL2 [] (by simp)

theorem scalarValue_test (x : Space3) (f : Test) :
    scalarValue x (includeScalar 2 f) = f x :=
  congrFun (scalarDerivativeBCF_test [] (by simp) f) x

theorem rateValue_test (f : Test) : ⇑(rateValue (includeRate f)) =ᵐ[volume] ⇑f :=
  rateDerivativeL2_test_ae [] (by simp) f

theorem gradientRate_ae (i : Axis) (u : ScalarCompletion 2) :
    ⇑(rateValue (gradientRate i u)) =ᵐ[volume] partialD (fun x => scalarValue x u) i := by
  unfold rateValue
  rw [gradientRate_derivative]
  change _ =ᵐ[volume] partialD (scalarDerivativeBCF [] (by simp) u) i
  rw [scalarDerivativeBCF_partialD]
  exact (scalarDerivativeBCF_ae_L2 [i] (by simp) (by simp) u).symm

theorem scalar_coordinate (a : Orders 2) (i j : Axis) (u : ScalarCompletion 2) :
    u.val a (i,j) = if j = 0 then (gradientRate i u).val a else 0 := by
  let P : ScalarCompletion 2 →L[ℝ] RealL2 :=
    PiLp.proj 2 (fun _ : Axis × Axis => RealL2) (𝕜 := ℝ) (i,j) ∘L
    PiLp.proj 2 (fun _ : Orders 2 => TensorL2) (𝕜 := ℝ) a ∘L (scalarSpace 2).subtypeL
  let Q : ScalarCompletion 2 →L[ℝ] RealL2 :=
    PiLp.proj 2 (fun _ : Orders 2 => RealL2) (𝕜 := ℝ) a ∘L rateSpace.subtypeL ∘L gradientRate i
  change P u = if j = 0 then Q u else 0
  refine (dense_scalar 2).induction_on u (isClosed_eq P.continuous ?_) ?_
  · by_cases hj : j = 0 <;> simp only [hj, ite_true, ite_false] <;> fun_prop
  intro f
  change scalarJets 2 f a (i,j) = if j = 0 then (gradientRate i (includeScalar 2 f)).val a else 0
  rw [gradientRate_test, scalarJets_apply]
  change scalarL2 ((if j = 0 then testD i else 0) (testDerivatives _ f)) =
    if j = 0 then scalarL2 (testDerivatives _ (testD i f)) else 0
  split <;> simp [testD_commutes]

theorem scalar_ext {u v : ScalarCompletion 2} (he : ∀ x, scalarValue x u = scalarValue x v) : u = v := by
  have hg (i : Axis) : gradientRate i u = gradientRate i v := by
    apply rate_ext
    apply Lp.ext
    exact (gradientRate_ae i u).trans
      ((congrArg (fun f : Function3 => partialD f i) (funext he)) ▸ (gradientRate_ae i v).symm)
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply PiLp.ext
  rintro ⟨i,j⟩
  rw [scalar_coordinate, scalar_coordinate, hg]

theorem scalarValue_tendsto (u : ScalarCompletion 2) :
    Tendsto (fun x => scalarValue x u) (Bornology.cobounded Space3) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd := mem_closure_iff_frequently.mp (dense_scalar 2 u)
  let P := scalarDerivativeBCF [] (by simp)
  have hn := (P.continuous.continuousAt (x := u)).tendsto.eventually
    (Metric.ball_mem_nhds (P u) (half_pos hε))
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := (hd.and_eventually hn).exists
  have ht : Tendsto f (Bornology.cobounded Space3) (𝓝 0) := by
    rw [Metric.cobounded_eq_cocompact]
    exact f.tendsto_cocompact
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with x hx
  have hdist : dist (scalarValue x u) (f x) < ε/2 := by
    rw [dist_comm, ← scalarValue_test x f]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hf
  exact (dist_triangle _ _ _).trans_lt (by simpa only [add_halves] using add_lt_add hdist hx)

private theorem test_mul_ae (f g : Test) :
    ⇑(rateValue (rateMul (includeScalar 2 f) (includeRate g))) =ᵐ[volume]
      fun x => scalarValue x (includeScalar 2 f) * rateValue (includeRate g) x := by
  rw [rateMul_test]
  filter_upwards [rateValue_test (multiplyTest f g), rateValue_test g] with x hx hx'
  rw [hx, hx', scalarValue_test, multiplyTest_apply]

theorem rateMul_ae (u : ScalarCompletion 2) (v : Rate) :
    ⇑(rateValue (rateMul u v)) =ᵐ[volume] fun x => scalarValue x u * rateValue v x := by
  let F := Prod.map (includeScalar 2) includeRate
  have hF : DenseRange F := (dense_scalar 2).prodMap dense_rate
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp (hF (u,v))
  choose t ht using hp
  let G := fun q : ScalarCompletion 2 × Rate => rateValue (rateMul q.1 q.2)
  have hG : Continuous G := by unfold G; fun_prop
  obtain ⟨n, hn, hprod⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hG.continuousAt.tendsto.comp hlim)).exists_seq_tendsto_ae
  obtain ⟨m, hm, hr⟩ := (tendstoInMeasure_of_tendsto_Lp
    (rateValue.continuous.continuousAt.tendsto.comp
      ((continuous_snd.continuousAt.tendsto.comp hlim).comp hn.tendsto_atTop))).exists_seq_tendsto_ae
  have hall (j : ℕ) : ⇑(G (p j)) =ᵐ[volume] fun x =>
      scalarValue x (p j).1 * rateValue (p j).2 x := by
    rw [← ht j]
    exact test_mul_ae _ _
  filter_upwards [hprod, hr, ae_all_iff.mpr hall] with x hx hx' he
  have hs := (scalarValue x).continuous.continuousAt.tendsto.comp
    ((continuous_fst.continuousAt.tendsto.comp hlim).comp (hn.tendsto_atTop.comp hm.tendsto_atTop))
  exact tendsto_nhds_unique (hx.comp hm.tendsto_atTop)
    ((hs.mul hx').congr' (Eventually.of_forall fun j => (he (n (m j))).symm))

end QG.Scalar.Geometry.Dirichlet
