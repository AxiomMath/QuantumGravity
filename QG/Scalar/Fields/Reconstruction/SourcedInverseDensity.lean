import QG.Scalar.Geometry.Dirichlet.PerturbMixed
import QG.Canonical.PlaneMargins

/-! The exact source density in the finite auxiliary coordinates. -/

noncomputable section
open Matrix Set Filter
open scoped Topology

namespace QG.Scalar.Fields
open QG.Scalar.Geometry
open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

abbrev SourceFieldCoordinates := ValueCoordinates × (ℝ × (Axis → ℝ))
abbrev SourceCoordinates := SourceFieldCoordinates × (Index → Index → ℝ)
abbrev SourceJetCoordinates := SourceCoordinates × AuxiliaryJetSpace

def sourceFieldOrigin : SourceFieldCoordinates := (((fun i j => kr i j),0,0),0)

def sourceFieldCoordinates (c : Constants) (y : Amp) (a : Aux) (r : Space3) : SourceFieldCoordinates :=
  ((baseDensityValues c y a r).coords, velocity y sc r, fun i => partialD (position y sc) i r)

def sourceBaseMetric (q : SourceJetCoordinates) : Tensor :=
  let h := Matrix.of fun i j => q.1.1.1.1 i j + q.2 (.inl (false,none)) * kr i j
  let N := 1 + (q.1.1.1.2.1 + q.2 (.inl (true,none)))
  let V := fun i => q.1.1.1.2.2 i + q.2 (.inl (true,some i))
  assemble h N V

private theorem sourceBaseMetric_eq_shiftBy (q : SourceJetCoordinates) :
    sourceBaseMetric q =
      let H := (DensityValues.ofCoords q.1.1.1).shiftBy (valuesOfJet q.2) 1
      assemble H.metric (1 + H.lapseCorrection) H.shift := by
  unfold sourceBaseMetric DensityValues.shiftBy DensityValues.ofCoords valuesOfJet
  simp only [one_smul, one_mul]
  rfl

def sourcePerturbedMetric (q : SourceJetCoordinates) : Tensor := sourceBaseMetric q + Matrix.of q.1.2

def sourceMetricMargins (g : Tensor) : Prop := 0 < (spatialBlock g).det ∧ g.det < 0

def metricScalarDensity (p : ℝ) (d : Axis → ℝ) (g : Tensor) : ℝ :=
  let h := spatialBlock g
  let v := Real.sqrt h.det
  lapseOf g * (p ^ 2 / (2 * v) + v / 2 * (∑ i, ∑ j, h⁻¹ i j * d i * d j)) +
    p * ∑ i, shiftOf g i * d i

def sourceJetDensity (q : SourceJetCoordinates) : ℝ :=
  metricScalarDensity q.1.1.2.1 q.1.1.2.2 (sourcePerturbedMetric q) -
    metricScalarDensity q.1.1.2.1 q.1.1.2.2 (sourceBaseMetric q)

theorem sourceBaseMetric_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (fun (q : SourceJetCoordinates) (i j : Index) => sourceBaseMetric q i j) := by
  have hEval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SourceJetCoordinates → Axis → F}
      (hf : ContDiff ℝ n f) (i : Axis) : ContDiff ℝ n (fun q => f q i) :=
    ((ContinuousLinearMap.proj (R := ℝ) i) : (Axis → F) →L[ℝ] F).contDiff.comp hf
  have hj (i : AuxiliaryJet) : ContDiff ℝ n (fun q : SourceJetCoordinates => q.2 i) :=
    (((ContinuousLinearMap.proj (R := ℝ) i) : AuxiliaryJetSpace →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  let h (q : SourceJetCoordinates) (i j : Axis) :=
    q.1.1.1.1 i j + q.2 (.inl (false,none)) * kr i j
  let N (q : SourceJetCoordinates) := 1 + (q.1.1.1.2.1 + q.2 (.inl (true,none)))
  let V (q : SourceJetCoordinates) (i : Axis) := q.1.1.1.2.2 i + q.2 (.inl (true,some i))
  let b (q : SourceJetCoordinates) (i : Axis) := ∑ j, h q i j * V q j
  have hh (i j : Axis) : ContDiff ℝ n (fun q => h q i j) :=
    (hEval (hEval contDiff_fst.fst.fst.fst i) j).add ((hj _).mul contDiff_const)
  have hN : ContDiff ℝ n N := contDiff_const.add (contDiff_fst.fst.fst.snd.fst.add (hj _))
  have hV (i : Axis) : ContDiff ℝ n (fun q => V q i) :=
    (hEval contDiff_fst.fst.fst.snd.snd i).add (hj _)
  have hb (i : Axis) : ContDiff ℝ n (fun q => b q i) :=
    ContDiff.sum fun j _ => (hh i j).mul (hV j)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact ((hN.pow 2).neg).add (ContDiff.sum fun i _ => (hb i).mul (hV i))
  · exact hb j
  · exact hb i
  · exact hh i j

theorem sourcePerturbedMetric_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun (q : SourceJetCoordinates) (i j : Index) => sourcePerturbedMetric q i j) := by
  change ContDiff ℝ n (fun q : SourceJetCoordinates =>
    (fun i j : Index => sourceBaseMetric q i j) + q.1.2)
  exact sourceBaseMetric_smooth.add contDiff_fst.snd

private theorem metric_det_diff {E k : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype k] [DecidableEq k] {p : E} {n : WithTop ℕ∞} {A : E → Matrix k k ℝ}
    (hA : ∀ i j, ContDiffAt ℝ n (fun q => A q i j) p) :
    ContDiffAt ℝ n (fun q => (A q).det) p := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have h (s : Finset k) : ContDiffAt ℝ n (fun q => ∏ j ∈ s, A q (σ j) j) p := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℝ)))
    | @insert j s hj ih => simpa only [Finset.prod_insert hj] using (hA (σ j) j).mul ih
  exact h Finset.univ

private theorem metric_inverse_diff {E k : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype k] [DecidableEq k] {p : E} {n : WithTop ℕ∞} {A : E → Matrix k k ℝ}
    (hA : ∀ i j, ContDiffAt ℝ n (fun q => A q i j) p) (hdet : (A p).det ≠ 0)
    (i j : k) : ContDiffAt ℝ n (fun q => (A q)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((metric_det_diff hA).inv hdet).mul
  apply metric_det_diff
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne ha] using hA a b

private theorem inv_time_det (g : Tensor) : g⁻¹ 0 0 = (spatialBlock g).det / g.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]

private theorem metricScalarDensity_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E} {n : WithTop ℕ∞} {p : E → ℝ} {d : E → Axis → ℝ} {g : E → Tensor}
    (hp : ContDiffAt ℝ n p q) (hd : ∀ i, ContDiffAt ℝ n (fun z => d z i) q)
    (hg : ∀ i j, ContDiffAt ℝ n (fun z => g z i j) q) (hgood : sourceMetricMargins (g q)) :
    ContDiffAt ℝ n (fun z => metricScalarDensity (p z) (d z) (g z)) q := by
  have hH (i j : Axis) : ContDiffAt ℝ n (fun z => spatialBlock (g z) i j) q := hg i.succ j.succ
  have hV := (metric_det_diff hH).sqrt hgood.1.ne'
  have hv₀ := (Real.sqrt_pos.2 hgood.1).ne'
  have hInv (i j : Axis) := metric_inverse_diff hH hgood.1.ne' i j
  have hs (i : Axis) : ContDiffAt ℝ n (fun z => shiftOf (g z) i) q :=
    ContDiffAt.sum fun j _ => (hInv i j).mul (hg 0 j.succ)
  have hnz : ((g q)⁻¹) 0 0 ≠ 0 := by
    rw [inv_time_det]
    exact div_ne_zero hgood.1.ne' hgood.2.ne
  have hn : ContDiffAt ℝ n (fun z => lapseOf (g z)) q := by
    have hi := metric_inverse_diff hg hgood.2.ne 0 0
    exact ((hi.inv hnz).neg).sqrt (neg_ne_zero.mpr (inv_ne_zero hnz))
  unfold metricScalarDensity
  exact (hn.mul (((hp.pow 2).div (contDiffAt_const.mul hV) (mul_ne_zero (by norm_num) hv₀)).add
    ((hV.div_const 2).mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hInv i j).mul (hd i)).mul (hd j))))).add
      (hp.mul (ContDiffAt.sum fun i _ => (hs i).mul (hd i)))

theorem sourceJetDensity_smooth (q : SourceJetCoordinates) (hbase : sourceMetricMargins (sourceBaseMetric q))
    (hpert : sourceMetricMargins (sourcePerturbedMetric q)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n sourceJetDensity q := by
  have hEval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SourceJetCoordinates → Axis → F}
      (hf : ContDiff ℝ n f) (i : Axis) : ContDiff ℝ n (fun q => f q i) :=
    ((ContinuousLinearMap.proj (R := ℝ) i) : (Axis → F) →L[ℝ] F).contDiff.comp hf
  have hG {f : SourceJetCoordinates → Tensor} (hf : ContDiff ℝ n (fun (q : SourceJetCoordinates) (i j : Index) => f q i j)) (i j : Index) :
      ContDiffAt ℝ n (fun q => f q i j) q := by
    have hi := ((ContinuousLinearMap.proj (R := ℝ) i) : (Index → Index → ℝ) →L[ℝ] (Index → ℝ)).contDiff.comp hf
    exact (((ContinuousLinearMap.proj (R := ℝ) j) : (Index → ℝ) →L[ℝ] ℝ).contDiff.comp hi).contDiffAt
  have hp : ContDiffAt ℝ n (fun p : SourceJetCoordinates => p.1.1.2.1) q :=
    contDiff_fst.fst.snd.fst.contDiffAt
  have hd (i : Axis) : ContDiffAt ℝ n (fun p : SourceJetCoordinates => p.1.1.2.2 i) q :=
    (hEval contDiff_fst.fst.snd.snd i).contDiffAt
  exact (metricScalarDensity_smooth hp hd (hG (f := sourcePerturbedMetric) sourcePerturbedMetric_smooth) hpert).sub
    (metricScalarDensity_smooth hp hd (hG (f := sourceBaseMetric) sourceBaseMetric_smooth) hbase)

theorem sourceJetDensity_eq_source (c : Constants) (y : Amp) (a v w : Aux)
    (m : Space3 → Tensor) (r : Space3) (t s : ℝ) :
    sourceJetDensity (((sourceFieldCoordinates c y a r, m r)),
      t • auxiliaryJetAt v r + s • auxiliaryJetAt w r) =
    Energy.source c y m (a + t • v + s • w) r := by
  have hv : DensityValues.ofCoords (baseDensityValues c y a r).coords = baseDensityValues c y a r := by
    generalize baseDensityValues c y a r = V
    cases V
    rfl
  have h := congrArg (fun H : DensityValues => assemble H.metric (1 + H.lapseCorrection) H.shift)
    (show (baseDensityValues c y a r).shiftBy (valuesOfJet (t • auxiliaryJetAt v r + s • auxiliaryJetAt w r)) 1 =
      baseDensityValues c y (a + t • v + s • w) r by
        simp only [baseDensityValues, valuesOfJet_shiftBy, valuesOfJet_at, densityValues_affine])
  change _ = liftMetric c y (a + t • v + s • w) r at h
  simp only [sourceJetDensity, sourcePerturbedMetric, sourceBaseMetric_eq_shiftBy, sourceFieldCoordinates, hv, h]
  rfl

end QG.Scalar.Fields
