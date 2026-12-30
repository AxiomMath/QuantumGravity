import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

/-! Regularity of the physical reduced acceleration on its denominator domain. -/

noncomputable section
open QG.ScalarModel Matrix Set

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private connectionRate inverseRate connectionRateProduct traceRateProduct ricciRateProduct
  metricJet scalarJet reducedRateProduct from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

abbrev PhysicalAccelerationInput :=
  (ReducedComponent → ℝ) × (ReducedRate → ℝ) × (Axis → Index → ℝ)

def physicalAccelerationDomain : Set PhysicalAccelerationInput :=
  {p | reducedInverse p.1 0 0 ≠ 0}

private theorem reducedInverse_analyticAt_of_time_ne {z : ReducedComponent → ℝ}
    (h : reducedInverse z 0 0 ≠ 0) (i j : Index) :
    AnalyticAt ℝ (fun v => reducedInverse v i j) z := by
  have hdet : (reducedMetric z).det ≠ 0 := by
    intro he
    apply h
    simp [reducedInverse, Matrix.inv_def, he]
  have hEntry (l : ReducedComponent) : AnalyticAt ℝ (fun v : ReducedComponent → ℝ => v l) z :=
    (ContinuousLinearMap.proj l : (ReducedComponent → ℝ) →L[ℝ] ℝ).analyticAt _
  have hM (a b : Index) : AnalyticAt ℝ (fun v => reducedMetric v a b) z :=
    analyticAt_const.fun_add (hEntry (.inl (a,b)))
  have hd {M : (ReducedComponent → ℝ) → Tensor}
      (hM : ∀ a b, AnalyticAt ℝ (fun v => M v a b) z) :
      AnalyticAt ℝ (fun v => (M v).det) z := by
    simp only [Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun a _ => hM (σ a) a)
  simp only [reducedInverse, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((hd hM).inv hdet).fun_mul
  apply hd
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_ne ha] using hM a b

theorem isOpen_physicalAccelerationDomain : IsOpen physicalAccelerationDomain := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  exact ((reducedInverse_analyticAt_of_time_ne hp 0 0).continuousAt.comp
    continuous_fst.continuousAt).eventually_ne hp

private theorem reducedPrincipal_analyticAt_of_time_ne {z : ReducedComponent → ℝ}
    (h : reducedInverse z 0 0 ≠ 0) (a : Axis) (b : Index) :
    AnalyticAt ℝ (fun v => reducedPrincipal v a b) z := by
  have hB := reducedInverse_analyticAt_of_time_ne h
  induction b using Fin.cases with
  | zero => exact (((hB a.succ 0).fun_add (hB 0 a.succ)).fun_neg).fun_div (hB 0 0) h
  | succ j => exact (hB a.succ j.succ).fun_neg.fun_div (hB 0 0) h

private theorem reducedQuadratic_analyticAt_of_time_ne (c : Constants) {z : ReducedComponent → ℝ}
    (h : reducedInverse z 0 0 ≠ 0) (j : ReducedComponent) (i k : ReducedRate) :
    AnalyticAt ℝ (fun v => reducedQuadratic c v j i k) z := by
  let U := metricJet (Pi.single i 1)
  let V := metricJet (Pi.single k 1)
  have hB := reducedInverse_analyticAt_of_time_ne h
  have hConnection (W : Index → Tensor) (a b d : Index) :
      AnalyticAt ℝ (fun z => connectionRate (reducedInverse z) W a b d) z :=
    (Finset.analyticAt_fun_sum _ fun l _ =>
      (hB a l).fun_mul analyticAt_const).fun_div analyticAt_const two_ne_zero
  have hInverse (a b d : Index) :
      AnalyticAt ℝ (fun z => inverseRate (reducedInverse z) U a b d) z := by
    simp only [inverseRate, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.analyticAt_fun_sum _ fun l _ =>
      (Finset.analyticAt_fun_sum _ fun q _ =>
        (hB b q).fun_mul analyticAt_const).fun_mul (hB l d)).fun_neg
  have hProduct (a b d e : Index) :
      AnalyticAt ℝ (fun z => connectionRateProduct (reducedInverse z) U V a b d e) z :=
    (Finset.analyticAt_fun_sum _ fun l _ =>
      (hInverse a b l).fun_mul analyticAt_const).fun_div analyticAt_const two_ne_zero
  have hTrace (a b : Index) :
      AnalyticAt ℝ (fun z => traceRateProduct (reducedInverse z) U V a b) z :=
    Finset.analyticAt_fun_sum _ fun l _ => Finset.analyticAt_fun_sum _ fun q _ =>
      (hInverse a l q).fun_mul analyticAt_const
  have hRicci (a b : Index) :
      AnalyticAt ℝ (fun z => ricciRateProduct (reducedInverse z) U V a b) z :=
    (Finset.analyticAt_fun_sum _ fun l _ =>
      ((hProduct l l b a).fun_sub (hProduct b l l a)).fun_add
        (Finset.analyticAt_fun_sum _ fun q _ =>
          ((hConnection U l l q).fun_mul (hConnection V q b a)).fun_sub
            ((hConnection U l b q).fun_mul (hConnection V q l a)))).fun_sub
      (((hTrace a b).fun_add (hTrace b a)).fun_div analyticAt_const two_ne_zero)
  rcases j with ab | u
  · exact ((analyticAt_const.fun_mul (hRicci ab.1 ab.2)).fun_sub analyticAt_const).fun_div (hB 0 0) h
  · exact analyticAt_const

theorem physicalAcceleration_contDiffOn (c : Constants) (j : ReducedComponent) :
    ContDiffOn ℝ 1 (fun p : PhysicalAccelerationInput => reducedAcceleration c p.1 j p.2.1 p.2.2)
      physicalAccelerationDomain := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hZ : ContDiffAt ℝ 1 (fun p : PhysicalAccelerationInput => p.1) p := contDiffAt_fst
  have hW (k : ReducedRate) : ContDiffAt ℝ 1 (fun p : PhysicalAccelerationInput => p.2.1 k) p :=
    (ContinuousLinearMap.proj k : (ReducedRate → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
      (contDiffAt_fst.comp p contDiffAt_snd)
  have hD (a : Axis) (b : Index) :
      ContDiffAt ℝ 1 (fun p : PhysicalAccelerationInput => p.2.2 a b) p :=
    (ContinuousLinearMap.proj b : (Index → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
      ((ContinuousLinearMap.proj a : (Axis → Index → ℝ) →L[ℝ] (Index → ℝ)).contDiff.contDiffAt.comp p
        (contDiffAt_snd.comp p contDiffAt_snd))
  unfold reducedAcceleration
  apply ContDiffAt.add
  · exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      (((reducedPrincipal_analyticAt_of_time_ne hp a b).contDiffAt).comp p hZ).mul (hD a b)
  · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
      (((reducedQuadratic_analyticAt_of_time_ne c hp j i k).contDiffAt).comp p hZ).mul ((hW i).mul (hW k))

end QG.Scalar.Geometry.AuxiliaryPrice
