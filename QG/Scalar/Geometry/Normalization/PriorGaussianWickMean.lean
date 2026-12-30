import QG.Scalar.Geometry.Normalization.PriorGaussianWhiteLaw
import QG.Boson.WickForm

/-! The exact cut Wick contraction on the finite prior. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

variable {p : Prior} {n k : ℕ} {S : Tangent}

private theorem centered_gaussian_wickMean (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q.PosSemidef)
    (B : Fin k → Fin k → ℝ) (u : Fin k → ℝ) (r : ℝ) :
    (∫ x, wickPoly B u r x ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) Q).map
        (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ))) =
      (∑ i, ∑ j, B i j * (Q i j - if i = j then 1 else 0)) + r := by
  classical
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) Q
  let π : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ) := WithLp.ofLp
  let μ := ν.map π
  have hm : Measurable π := (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hνLp (i : Fin k) : MemLp (fun x : EuclideanSpace ℝ (Fin k) => x i) 2 ν := by
    exact (memLp_id_gaussianReal (μ := 0) (v := (Q i i).toNNReal) 2).comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian hQ)
  have hμLp (i : Fin k) : MemLp (fun x : Fin k → ℝ => x i) 2 μ :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm.aemeasurable).2 (hνLp i)
  have hνmean (i : Fin k) : (∫ x, (x : EuclideanSpace ℝ (Fin k)) i ∂ν) = 0 := by
    have hi := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k))) hQ (i := i)
    have he := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) Q) hi.measurable.aemeasurable
      (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (id : ℝ → ℝ) _)
    rw [hi.map_eq] at he
    exact he.symm.trans integral_id_gaussianReal
  have hμmean (i : Fin k) : (∫ x, (x : Fin k → ℝ) i ∂μ) = 0 :=
    (integral_map hm.aemeasurable (measurable_pi_apply i).aestronglyMeasurable).trans (hνmean i)
  have hμmul (i j : Fin k) : (∫ x : Fin k → ℝ, x i * x j ∂μ) = Q i j := by
    have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k))) hQ i j
    rw [covariance_eq_sub (hνLp i) (hνLp j), hνmean i, hνmean j, zero_mul, sub_zero] at h
    change (∫ x, ((fun y : Fin k → ℝ => y i) * (fun y : Fin k → ℝ => y j)) x ∂ν.map π) = Q i j
    rw [integral_map hm.aemeasurable
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    exact h
  have hmono (i j : Fin k) :
      Integrable (fun x : Fin k → ℝ => B i j * (x i * x j - if i = j then 1 else 0)) μ :=
    (((hμLp i).integrable_mul (hμLp j)).sub (integrable_const _)).const_mul _
  have hquad : Integrable (wickQuad B) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hmono i j
  have hlin : Integrable (wickLinear u) μ :=
    integrable_finsetSum _ fun i _ => ((hμLp i).integrable (by norm_num)).const_mul _
  change (∫ x, wickPoly B u r x ∂μ) = _
  change (∫ x, (wickQuad B + wickLinear u) x + r ∂μ) = _
  rw [integral_add (hquad.add hlin) (integrable_const _)]
  simp only [Pi.add_apply]
  rw [integral_add hquad hlin, integral_const]
  simp only [probReal_univ, one_smul]
  unfold wickQuad wickLinear
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hmono i j),
    integral_finsetSum _ (fun i _ => ((hμLp i).integrable (by norm_num)).const_mul _)]
  have hq (i : Fin k) :
      (∫ x : Fin k → ℝ, ∑ j, B i j * (x i * x j - if i = j then 1 else 0) ∂μ) =
        ∑ j, B i j * (Q i j - if i = j then 1 else 0) := by
    rw [integral_finsetSum _ (fun j _ => hmono i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    have hint : Integrable (fun x : Fin k → ℝ => x i * x j) μ :=
      (hμLp i).integrable_mul (hμLp j)
    rw [integral_sub hint (integrable_const _), hμmul, integral_const, probReal_univ, one_smul]
  simp only [hq, integral_const_mul, hμmean, mul_zero, Finset.sum_const_zero, add_zero]

/-- The finite cut Wick mean is the exact projected covariance contraction
with the vacuum subtracted on each diagonal coordinate. -/
theorem white_prior_wickMean {H : Hilbert} (F : Sectors H) (D : Difference p n S)
    (ρ : State H) {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (k : ℕ)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (F.displacement (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    (P : WickForm) :
    (∫ x, P.poly b k x ∂QG.Witness.stateLaw ρ (F.joint b k)) =
      (∑ l, D.weight l *
        P.B (project b k (shift (dilate L (D.dir l)))) (project b k (shift (dilate L (D.dir l))))) + P.r := by
  rw [white_prior_law F D ρ hL b k hρ]
  change (∫ x, wickPoly (fun i j => P.matrix b i.val j.val) (fun i => P.linear b i.val) P.r x ∂_) = _
  rw [centered_gaussian_wickMean _ (whiteCovariance_posSemidef D hL b k)]
  simp_rw [whiteCovariance_sub_entry, project, P.bilinear_assemble, Finset.mul_sum]
  congr 1
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The finite means converge to the unprojected contraction on the same
prior. Each signed direction converges in the real white Hilbert norm. -/
theorem white_prior_wickMean_tendsto {H : Hilbert} (F : Sectors H) (D : Difference p n S)
    (ρ : State H) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (F.displacement (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    (P : WickForm) :
    Tendsto (fun k => ∫ x, P.poly b k x ∂QG.Witness.stateLaw ρ (F.joint b k)) atTop
      (𝓝 ((∑ l, D.weight l * P.B (shift (dilate L (D.dir l))) (shift (dilate L (D.dir l)))) + P.r)) := by
  simp_rw [white_prior_wickMean F D ρ hL b _ hρ P]
  apply Tendsto.add_const
  apply tendsto_finsetSum
  intro l _
  let x := shift (dilate L (D.dir l))
  have h := project_tendsto b x
  exact (((P.B.continuous.clm_apply continuous_id).tendsto x).comp h).const_mul _

end QG.Scalar.Geometry.PriorGaussian
