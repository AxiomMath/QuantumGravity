import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyCoefficientBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialWaveGauge
import QG.Scalar.Geometry.Spacetime.ADMLegendre

/-! The harmonic first metric jet expressed in the finite ADM rate list. -/

noncomputable section
open Filter Matrix
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Geometry

private abbrev RateMap := (RateIndex → ℝ) →ₗ[ℝ] ℝ

private def metricRate (k i j : Axis) : RateMap := LinearMap.proj (.inl (k, i, j))

private def momentumRate (i j : Axis) : RateMap := LinearMap.proj (.inr (.inl (i, j)))

private def lapseRate (k : Axis) : RateMap := LinearMap.proj (.inr (.inr (.inr (.inr (.inl k)))))

private def shiftRate (k j : Axis) : RateMap := LinearMap.proj (.inr (.inr (.inr (.inr (.inr (k, j))))))

private def assembledMetric (H : DensityValues) : Tensor :=
  assemble H.metric (1 + H.lapseCorrection) H.shift

private def shiftLowerRate (H : DensityValues) (k i : Axis) : RateMap :=
  ∑ j, (H.shift j • metricRate k i j + H.metric i j • shiftRate k j)

private def assembledMetricRate (H : DensityValues) (k : Axis) : Index → Index → RateMap :=
  Fin.cases (Fin.cases
      ((-2 * (1 + H.lapseCorrection)) • lapseRate k +
        ∑ i, (H.shift i • shiftLowerRate H k i + (∑ j, H.metric i j * H.shift j) • shiftRate k i))
      (shiftLowerRate H k))
    (fun i => Fin.cases (shiftLowerRate H k i) (metricRate k i))

private def spatialVelocityRate (c : Constants) (H : DensityValues) (i j : Axis) : RateMap :=
  (2 * (1 + H.lapseCorrection) * (c.gamma / Real.sqrt H.metric.det)) •
      (∑ a, ∑ b, (H.metric i a * H.metric b j - H.metric a b * H.metric i j / 2) • momentumRate a b) +
    ∑ k, (H.shift k • metricRate k i j + H.metric k j • shiftRate i k + H.metric i k • shiftRate j k)

private def rawMetricRate (c : Constants) (H : DensityValues) : Index → Index → Index → RateMap :=
  Fin.cases (Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (spatialVelocityRate c H i)))
    (assembledMetricRate H)

private def harmonicSourceRate (B : Tensor) (J : Index → Index → Index → RateMap) (i : Index) : RateMap :=
  ∑ a, ∑ b, B a b • (J a b i - (1 / 2 : ℝ) • J i a b)

private def harmonicTimeRate (B : Tensor) (J : Index → Index → Index → RateMap) : Index → RateMap :=
  Fin.cases ((-2 / B 0 0) • harmonicSourceRate B J 0)
    (fun i => (-1 / B 0 0) • harmonicSourceRate B J i.succ)

private def harmonicCorrectionRate (B : Tensor) (J : Index → Index → Index → RateMap) :
    Index → Index → Index → RateMap :=
  Fin.cases (Fin.cases (harmonicTimeRate B J)
    (fun i => Fin.cases (harmonicTimeRate B J i.succ) (fun _ => 0))) (fun _ _ _ => 0)

private def metricCauchyRate (c : Constants) (H : DensityValues) (k i j : Index) : RateMap :=
  rawMetricRate c H k i j + harmonicCorrectionRate (assembledMetric H)⁻¹ (rawMetricRate c H) k i j

/-- The coefficients of the complete first metric jet in the affine rate list. -/
def metricCauchyCoefficient (c : Constants) (p : Index × Index × Index) (j : RateIndex)
    (z : ValueIndex → ℝ) : ℝ :=
  metricCauchyRate c (perturbValues (valueCoordinateMap z)) p.1 p.2.1 p.2.2 (Pi.single j 1)

private theorem analyticAt_metricDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (ValueIndex → ℝ) → Matrix ι ι ℝ}
    (hM : ∀ i j, AnalyticAt ℝ (fun z => M z i j) 0) :
    AnalyticAt ℝ (fun z => (M z).det) 0 := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun i _ => hM (σ i) i)

private theorem analyticAt_metricInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (ValueIndex → ℝ) → Matrix ι ι ℝ}
    (hM : ∀ i j, AnalyticAt ℝ (fun z => M z i j) 0) (hdet : (M 0).det ≠ 0) (i j : ι) :
    AnalyticAt ℝ (fun z => (M z)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  apply ((analyticAt_metricDet hM).inv hdet).fun_mul
  apply analyticAt_metricDet
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_ne ha] using hM a b

private theorem analyticAt_metricSqrt {f : (ValueIndex → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf₀ : 0 < f 0) : AnalyticAt ℝ (fun z => Real.sqrt (f z)) 0 := by
  have hLog : AnalyticAt ℝ Real.log (f 0) := analyticAt_id.log hf₀
  have hLogF : AnalyticAt ℝ (fun z => Real.log (f z)) 0 := hLog.comp (f := f) hf
  have he : AnalyticAt ℝ (fun z => Real.exp (Real.log (f z) * (1 / 2))) 0 :=
    analyticAt_rexp.comp (hLogF.fun_mul analyticAt_const)
  refine he.congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hf₀)] with z hz
  exact ((Real.sqrt_eq_rpow _).trans (Real.rpow_def_of_pos hz _)).symm

private theorem analyticAt_metricCauchyRate (c : Constants) (w : RateIndex → ℝ) (k i j : Index) :
    AnalyticAt ℝ (fun z : ValueIndex → ℝ =>
      metricCauchyRate c (perturbValues (valueCoordinateMap z)) k i j w) 0 := by
  let H (z : ValueIndex → ℝ) := perturbValues (valueCoordinateMap z)
  let M (z : ValueIndex → ℝ) := assembledMetric (H z)
  let B (z : ValueIndex → ℝ) := (M z)⁻¹
  let J (z : ValueIndex → ℝ) := rawMetricRate c (H z)
  have hEntry (l : ValueIndex) : AnalyticAt ℝ (fun z : ValueIndex → ℝ => z l) 0 :=
    (ContinuousLinearMap.proj l : (ValueIndex → ℝ) →L[ℝ] ℝ).analyticAt _
  have hh (a b : Axis) : AnalyticAt ℝ (fun z => (H z).metric a b) 0 :=
    analyticAt_const.fun_add (hEntry (.inl (a, b)))
  have hN : AnalyticAt ℝ (fun z => 1 + (H z).lapseCorrection) 0 :=
    analyticAt_const.fun_add (hEntry (.inr (.inl ())))
  have hV (a : Axis) : AnalyticAt ℝ (fun z => (H z).shift a) 0 := hEntry (.inr (.inr a))
  have hb (a : Axis) : AnalyticAt ℝ (fun z => ∑ b, (H z).metric a b * (H z).shift b) 0 :=
    Finset.analyticAt_fun_sum _ fun b _ => (hh a b).fun_mul (hV b)
  have hM (a b : Index) : AnalyticAt ℝ (fun z => M z a b) 0 := by
    refine Fin.cases (Fin.cases ?_ (fun b => hb b) b)
      (fun a => Fin.cases (hb a) (hh a) b) a
    simpa only [M, assembledMetric, assemble, Matrix.of_apply, Fin.cases_zero, pow_two] using
      (hN.fun_mul hN).fun_neg.fun_add (Finset.analyticAt_fun_sum _ fun a _ => (hb a).fun_mul (hV a))
  have hFlat : M 0 = assemble (1 : Mat3) 1 0 := by simp [M, H, assembledMetric, flatValues]
  have hOne : (1 : Mat3).PosDef := Matrix.PosDef.one
  have hB (a b : Index) : AnalyticAt ℝ (fun z => B z a b) 0 := by
    apply analyticAt_metricInverse hM _ a b
    rw [hFlat, ADM.det_assemble _ _ _ Matrix.isSymm_one]
    simp
  have hB₀ : B 0 0 0 ≠ 0 := by
    have he : B 0 0 0 = -1 / (1 : ℝ) ^ 2 := by
      simpa only [B, hFlat] using inverse_assemble_time_time (1 : Mat3) 1 0 hOne zero_lt_one
    rw [he]
    norm_num
  have hDet : 0 < ((H 0).metric).det := by simp [H, flatValues]
  have hRoot := analyticAt_metricSqrt (analyticAt_metricDet hh) hDet
  have hScale : AnalyticAt ℝ (fun z => 2 * (1 + (H z).lapseCorrection) *
      (c.gamma / Real.sqrt (H z).metric.det)) 0 :=
    (analyticAt_const.fun_mul hN).fun_mul (analyticAt_const.fun_mul
      (hRoot.inv (Real.sqrt_pos.mpr hDet).ne'))
  have hLower (a b : Axis) : AnalyticAt ℝ (fun z => shiftLowerRate (H z) a b w) 0 := by
    simp only [shiftLowerRate, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun k _ => ((hV k).fun_mul analyticAt_const).fun_add
      ((hh b k).fun_mul analyticAt_const)
  have hSpatial (a b : Axis) : AnalyticAt ℝ (fun z => spatialVelocityRate c (H z) a b w) 0 := by
    simp only [spatialVelocityRate, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    refine (hScale.fun_mul (Finset.analyticAt_fun_sum _ fun u _ => Finset.analyticAt_fun_sum _ fun v _ => ?_)).fun_add
      (Finset.analyticAt_fun_sum _ fun l _ => ?_)
    · exact (((hh a u).fun_mul (hh v b)).fun_sub (((hh u v).fun_mul (hh a b)).fun_div
        analyticAt_const two_ne_zero)).fun_mul analyticAt_const
    · exact (((hV l).fun_mul analyticAt_const).fun_add ((hh l b).fun_mul analyticAt_const)).fun_add
        ((hh a l).fun_mul analyticAt_const)
  have hAssembled (a : Axis) (b d : Index) :
      AnalyticAt ℝ (fun z => assembledMetricRate (H z) a b d w) 0 := by
    refine Fin.cases (Fin.cases ?_ (fun d => hLower a d) d)
      (fun b => Fin.cases (hLower a b) (fun d => ?_) d) b
    · simp only [assembledMetricRate, Fin.cases_zero, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      exact ((analyticAt_const.fun_mul hN).fun_mul analyticAt_const).fun_add
        (Finset.analyticAt_fun_sum _ fun l _ => ((hV l).fun_mul (hLower a l)).fun_add
          ((hb l).fun_mul analyticAt_const))
    · exact analyticAt_const
  have hJ (a b d : Index) : AnalyticAt ℝ (fun z => J z a b d w) 0 := by
    refine Fin.cases ?_ (fun a => hAssembled a b d) a
    refine Fin.cases ?_ (fun b => Fin.cases ?_ (hSpatial b) d) b <;> exact analyticAt_const
  have hSource (a : Index) : AnalyticAt ℝ (fun z => harmonicSourceRate (B z) (J z) a w) 0 := by
    simp only [harmonicSourceRate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun u _ => Finset.analyticAt_fun_sum _ fun v _ =>
      (hB u v).fun_mul ((hJ u v a).fun_sub (analyticAt_const.fun_mul (hJ a u v)))
  have hTime (a : Index) : AnalyticAt ℝ (fun z => harmonicTimeRate (B z) (J z) a w) 0 := by
    have hTimeConst (r : ℝ) (d : Index) : AnalyticAt ℝ
        (fun z => (r / B z 0 0) * harmonicSourceRate (B z) (J z) d w) 0 :=
      (analyticAt_const.fun_div (hB 0 0) hB₀).fun_mul (hSource d)
    exact Fin.cases (hTimeConst (-2) 0) (fun d => hTimeConst (-1) d.succ) a
  have hCorrection (a b d : Index) :
      AnalyticAt ℝ (fun z => harmonicCorrectionRate (B z) (J z) a b d w) 0 := by
    refine Fin.cases ?_ (fun _ => analyticAt_const) a
    exact Fin.cases (hTime d) (fun b => Fin.cases (hTime b.succ) (fun _ => analyticAt_const) d) b
  exact (hJ k i j).fun_add (hCorrection k i j)

theorem analyticAt_metricCauchyCoefficient (c : Constants) (p : Index × Index × Index) (j : RateIndex) :
    AnalyticAt ℝ (metricCauchyCoefficient c p j) 0 :=
  analyticAt_metricCauchyRate c (Pi.single j 1) p.1 p.2.1 p.2.2

/-- The uncorrected metric jet built from the canonical rate variables. -/
def rawMetricCauchyJet (c : Constants) (H : DensityValues) (D : DensityRates) (k : Index) : Tensor :=
  Matrix.of fun i j => rawMetricRate c H k i j D.entry

private theorem harmonicCorrectionRate_eq (B : Tensor) (R : Index → Index → Index → RateMap)
    (w : RateIndex → ℝ) (k i j : Index) :
    let J : Index → Tensor := fun k => Matrix.of fun i j => R k i j w
    R k i j w + harmonicCorrectionRate B R k i j w = harmonicCauchyJet B J k i j := by
  let J : Index → Tensor := fun k => Matrix.of fun i j => R k i j w
  have hSource (l : Index) : harmonicSourceRate B R l w = cauchyHarmonicSource B J l := by
    simp only [harmonicSourceRate, cauchyHarmonicSource, J, Matrix.of_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change R k i j w + harmonicCorrectionRate B R k i j w = harmonicCauchyJet B J k i j
  refine Fin.cases ?_ (fun k => ?_) k
  · have h00 : R 0 0 0 w + harmonicCorrectionRate B R 0 0 0 w = harmonicCauchyJet B J 0 0 0 := by
      change R 0 0 0 w + (-2 / B 0 0) * harmonicSourceRate B R 0 w =
        R 0 0 0 w + (-2 * cauchyHarmonicSource B J 0 / B 0 0)
      rw [hSource]
      ring
    have hRow (l : Axis) : (-1 / B 0 0) * harmonicSourceRate B R l.succ w =
        -cauchyHarmonicSource B J l.succ / B 0 0 := by
      rw [hSource]
      ring
    refine Fin.cases (Fin.cases h00 (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · exact congrArg (R 0 0 j.succ w + ·) (hRow j)
    · exact congrArg (R 0 i.succ 0 w + ·) (hRow i)
    · rw [harmonicCauchyJet_spatialVelocity]
      change R 0 i.succ j.succ w + 0 = R 0 i.succ j.succ w
      exact add_zero _
  · rw [harmonicCauchyJet_spatial]
    change R k.succ i j w + 0 = R k.succ i j w
    exact add_zero _

/-- Evaluating the finite coefficient sum gives the same algebraic harmonic
completion used by the affine Cauchy extension. -/
theorem metricCauchyCoefficient_sum (c : Constants) (H : DensityValues) (D : DensityRates)
    (k i j : Index) :
    ∑ l, metricCauchyCoefficient c (k, i, j) l (densityValueOffset H) * D.entry l =
      harmonicCauchyJet (assemble H.metric (1 + H.lapseCorrection) H.shift)⁻¹
        (rawMetricCauchyJet c H D) k i j := by
  let F := metricCauchyRate c H k i j
  have h : F D.entry = ∑ l, F (Pi.single l 1) * D.entry l := by
    conv_lhs => rw [pi_single_expand D.entry]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  simp only [metricCauchyCoefficient, perturbValues_densityValueOffset]
  rw [← show F D.entry = _ from h]
  exact harmonicCorrectionRate_eq (assembledMetric H)⁻¹ (rawMetricRate c H) D.entry k i j

private theorem spatialVelocityRate_eq (c : Constants) (H : DensityValues) (D : DensityRates)
    (i j : Axis) : spatialVelocityRate c H i j D.entry =
      2 * (1 + H.lapseCorrection) * ADM.canonicalSecondForm c.gamma H.metric D.momentum i j +
        metricLieOfRates H D i j := by
  let h := H.metric
  let P := D.momentum
  have hm : (∑ a, ∑ b, (h i a * h b j - h a b * h i j / 2) * P a b) =
      (h * P * h) i j - (dot3 h P / 2) * h i j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp only [dot3, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [spatialVelocityRate, ADM.canonicalSecondForm, metricLieOfRates, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, metricRate, momentumRate, shiftRate, LinearMap.proj_apply, DensityRates.entry]
  rw [show _ = _ from hm]
  ring

/-- The time row before gauge completion prescribes the ADM metric velocity
in the spatial block, with the other entries available for the gauge. -/
theorem rawMetricCauchyJet_time (c : Constants) (H : DensityValues) (D : DensityRates) :
    rawMetricCauchyJet c H D 0 = Matrix.of (Fin.cases (fun _ => 0) fun i =>
      Fin.cases 0 fun j => 2 * (1 + H.lapseCorrection) *
        ADM.canonicalSecondForm c.gamma H.metric D.momentum i j + metricLieOfRates H D i j) := by
  ext i j
  exact Fin.cases rfl (fun i => Fin.cases rfl (spatialVelocityRate_eq c H D i) j) i

/-- The spatial rows of the raw jet are the derivatives of the assembled
metric. Only first differentiability of the ADM values is required. -/
theorem rawMetricCauchyJet_space (c : Constants) (y : Amp) (a : Aux) (x : Space3)
    (hh : ∀ i j, DifferentiableAt ℝ (fun r => spatialMetric c y a r i j) x)
    (hN : DifferentiableAt ℝ a.2.1 x) (hV : ∀ j, DifferentiableAt ℝ (a.2.2 j) x) (k : Axis) :
    rawMetricCauchyJet c (baseDensityValues c y a x) (baseDensityRates c y a x) k.succ =
      matD (liftMetric c y a) k x := by
  let h := spatialMetric c y a
  let n : Function3 := fun r => 1 + a.2.1 r
  let v := a.2.2
  let b (i : Axis) : Function3 := fun r => ∑ j, h r i j * v j r
  have hN' : DifferentiableAt ℝ n x := hN.const_add 1
  have hb (i : Axis) : DifferentiableAt ℝ (b i) x :=
    DifferentiableAt.fun_sum fun j _ => (hh i j).mul (hV j)
  have hDb (i : Axis) : partialD (b i) k x =
      shiftLowerRate (baseDensityValues c y a x) k i (baseDensityRates c y a x).entry := by
    change partialD (fun r => ∑ j, h r i j * v j r) k x = _
    rw [partialD_sum Finset.univ (f := fun j r => h r i j * v j r)
      (fun j _ => (hh i j).mul (hV j))]
    simp only [shiftLowerRate, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, shiftRate, metricRate, LinearMap.proj_apply, DensityRates.entry]
    exact Finset.sum_congr rfl fun j _ => by
      rw [partialD_mul (hh i j) (hV j)]
      change h x i j * partialD (v j) k x + v j x * partialD (fun r => h r i j) k x = _
      exact add_comm _ _
  have hDn : partialD n k x = partialD a.2.1 k x := by
    simp only [n, partialD, fderiv_const_add]
  have h00 : partialD (fun r => -n r ^ 2 + ∑ i, b i r * v i r) k x =
      ((-2 * (1 + a.2.1 x)) • lapseRate k +
        ∑ i, (v i x • shiftLowerRate (baseDensityValues c y a x) k i + b i x • shiftRate k i))
          (baseDensityRates c y a x).entry := by
    have hv (i : Axis) := (hb i).mul (hV i)
    have hsum : DifferentiableAt ℝ (fun r => ∑ i, b i r * v i r) x :=
      DifferentiableAt.fun_sum fun i _ => hv i
    have hleft : DifferentiableAt ℝ (fun r => -(n r ^ 2)) x := (hN'.pow 2).neg
    have hAdd : partialD (fun r => -n r ^ 2 + ∑ i, b i r * v i r) k x =
        partialD (fun r => -(n r ^ 2)) k x + partialD (fun r => ∑ i, b i r * v i r) k x := by
      simp [partialD, fderiv_fun_add hleft hsum]
    have hPow : partialD (fun r => -(n r ^ 2)) k x =
        -2 * n x * partialD n k x := by
      rw [show (fun r => -(n r ^ 2)) = fun r => (-1 : ℝ) * (n r * n r) by
        funext r; ring, partialD_scale]
      change -1 * partialD (fun r => n r * n r) k x = _
      rw [partialD_mul hN' hN' (f := n) (g := n)]
      ring
    rw [hAdd, hPow, hDn, partialD_sum Finset.univ (f := fun i r => b i r * v i r) (fun i _ => hv i)]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      lapseRate, shiftRate, LinearMap.proj_apply, DensityRates.entry]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [partialD_mul (hb i) (hV i) (f := b i) (g := v i), hDb i]
      exact add_comm _ _
  ext i j
  symm
  exact Fin.cases (Fin.cases h00 (fun j => hDb j) j)
    (fun i => Fin.cases (hDb i) (fun j => rfl) j) i

end QG.Scalar.Geometry.AuxiliaryPrice
