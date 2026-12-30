import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierDevelopedADMSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyCoefficientBudget

/-! Analytic value coordinates and the analytic coefficients of the
linear map from reduced first derivatives to canonical rates. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private reducedMetric_zero from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

private theorem analytic_sqrt_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z : E} (hf : AnalyticAt ℝ f z) (hz : 0 < f z) :
    AnalyticAt ℝ (fun y => Real.sqrt (f y)) z := by
  have hLog : AnalyticAt ℝ Real.log (f z) :=
    (show AnalyticAt ℝ (fun x : ℝ => x) (f z) from analyticAt_id).log hz
  have hg : AnalyticAt ℝ (fun y => Real.exp (Real.log (f y) * (1 / 2))) z :=
    analyticAt_rexp.comp ((hLog.comp hf).fun_mul analyticAt_const)
  refine hg.congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  exact ((Real.sqrt_eq_rpow _).trans (Real.rpow_def_of_pos hy _)).symm

private theorem analyticAt_spatialReducedMetric (z : ReducedComponent → ℝ) (i j : Axis) :
    AnalyticAt ℝ (fun v => spatialBlock (reducedMetric v) i j) z := by
  change AnalyticAt ℝ (fun v => flat4 i.succ j.succ + v (.inl (i.succ,j.succ))) z
  let L : (ReducedComponent → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i.succ,j.succ))
  have hL : AnalyticAt ℝ (fun v : ReducedComponent → ℝ => v (.inl (i.succ,j.succ))) z := L.analyticAt _
  exact analyticAt_const.fun_add hL

private theorem analyticAt_reducedMetricEntry (z : ReducedComponent → ℝ) (i j : Index) :
    AnalyticAt ℝ (fun v => reducedMetric v i j) z := by
  change AnalyticAt ℝ (fun v => flat4 i j + v (.inl (i,j))) z
  let L : (ReducedComponent → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i,j))
  have hL : AnalyticAt ℝ (fun v : ReducedComponent → ℝ => v (.inl (i,j))) z := L.analyticAt _
  exact analyticAt_const.fun_add hL

private theorem analyticAt_det_spatialReducedMetric (z : ReducedComponent → ℝ) :
    AnalyticAt ℝ (fun v => (spatialBlock (reducedMetric v)).det) z := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun i _ => analyticAt_spatialReducedMetric z (σ i) i)

private theorem analyticAt_inv_spatialReducedMetric (z : ReducedComponent → ℝ)
    (hz : (spatialBlock (reducedMetric z)).det ≠ 0) (i j : Axis) :
    AnalyticAt ℝ (fun v => (spatialBlock (reducedMetric v))⁻¹ i j) z := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((analyticAt_det_spatialReducedMetric z).inv hz).fun_mul
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun k _ => ?_)
  by_cases h : σ k = j
  · simp only [Matrix.updateRow_apply, h, ite_eq_left]
    exact analyticAt_const
  · simp only [Matrix.updateRow_apply, h]
    exact analyticAt_spatialReducedMetric z (σ k) k

theorem analyticAt_developedShift (z : ReducedComponent → ℝ)
    (hz : (spatialBlock (reducedMetric z)).det ≠ 0) (i : Axis) :
    AnalyticAt ℝ (fun v => shiftOf (reducedMetric v) i) z := by
  unfold shiftOf
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_inv_spatialReducedMetric z hz i j).fun_mul (analyticAt_reducedMetricEntry z 0 j.succ)

theorem analyticAt_developedLapse (z : ReducedComponent → ℝ)
    (hz : (spatialBlock (reducedMetric z)).det ≠ 0) (hN : 0 < ADM.blockLapseSq (reducedMetric z)) :
    AnalyticAt ℝ (fun v => ADM.blockLapse (reducedMetric v)) z := by
  have hSq : AnalyticAt ℝ (fun z => ADM.blockLapseSq (reducedMetric z)) z := by
    unfold ADM.blockLapseSq dotProduct
    exact (Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_reducedMetricEntry z 0 j.succ).fun_mul (analyticAt_developedShift z hz j)).sub
        (analyticAt_reducedMetricEntry z 0 0)
  exact analytic_sqrt_of_pos hSq hN

private theorem developed_flat_margins :
    (spatialBlock (reducedMetric 0)).PosDef ∧ ADM.blockLapseSq (reducedMetric 0) = 1 := by
  rw [reducedMetric_zero, Energy.spatialBlock_assemble]
  exact ⟨Matrix.PosDef.one, by simpa using ADM.blockLapseSq_assemble (1 : Mat3) 1 0 Matrix.PosDef.one⟩

theorem developedDensityValueOffset_zero (i : ValueIndex) :
    densityValueOffset (developedDensityValues 0) i = 0 := by
  rcases i with ⟨i,j⟩ | ⟨⟩ | i
  · simp [developedDensityValues, densityValueOffset, reducedMetric_zero,
      Energy.spatialBlock_assemble, Matrix.one_apply, kr]
  · simp [developedDensityValues, densityValueOffset, ADM.blockLapse, developed_flat_margins.2]
  · simpa [developedDensityValues, densityValueOffset, reducedMetric_zero] using
      congrFun (Energy.shiftOf_assemble (1 : Mat3) 1 0 Matrix.PosDef.one) i

theorem analyticAt_developedDensityValueOffset (i : ValueIndex) :
    AnalyticAt ℝ (fun z => densityValueOffset (developedDensityValues z) i) 0 := by
  have hd := developed_flat_margins.1.det_pos.ne'
  have hn : 0 < ADM.blockLapseSq (reducedMetric 0) := by rw [developed_flat_margins.2]; norm_num
  rcases i with ⟨i,j⟩ | ⟨⟩ | i
  · exact (analyticAt_spatialReducedMetric 0 i j).sub analyticAt_const
  · exact (analyticAt_developedLapse 0 hd hn).sub analyticAt_const
  · exact analyticAt_developedShift 0 hd i

private theorem analyticAt_developedRate (c : Constants) (r : Index → ReducedComponent → ℝ)
    (i : RateIndex) : AnalyticAt ℝ (fun z => (developedDensityRates c z r).entry i) 0 := by
  let h (z : ReducedComponent → ℝ) := spatialBlock (reducedMetric z)
  let N (z : ReducedComponent → ℝ) := ADM.blockLapse (reducedMetric z)
  let V (z : ReducedComponent → ℝ) := shiftOf (reducedMetric z)
  have hd := developed_flat_margins.1.det_pos
  have hn : 0 < ADM.blockLapseSq (reducedMetric 0) := by rw [developed_flat_margins.2]; norm_num
  have hN := analyticAt_developedLapse 0 hd.ne' hn
  have hN0 : 0 < N 0 := Real.sqrt_pos.mpr hn
  have hV := analyticAt_developedShift 0 hd.ne'
  have hRoot : AnalyticAt ℝ (fun z => Real.sqrt (h z).det) 0 :=
    analytic_sqrt_of_pos (analyticAt_det_spatialReducedMetric 0) hd
  let dV (i j : Axis) (z : ReducedComponent → ℝ) :=
    fderiv ℝ (fun v => V v j) z (r i.succ)
  have hdV (i j : Axis) : AnalyticAt ℝ (dV i j) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (r i.succ)).analyticAt _).comp (hV j).fderiv
  let K (z : ReducedComponent → ℝ) : Mat3 := Matrix.of fun i j =>
    (r 0 (.inl (i.succ,j.succ)) -
      ∑ k, (V z k * r k.succ (.inl (i.succ,j.succ)) +
        h z k j * dV i k z + h z i k * dV j k z)) / (2 * N z)
  have hK (i j : Axis) : AnalyticAt ℝ (fun z => K z i j) 0 := by
    apply AnalyticAt.fun_div _ (analyticAt_const.fun_mul hN) (mul_ne_zero (by norm_num) hN0.ne')
    exact analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun k _ =>
      (((hV k).fun_mul analyticAt_const).fun_add
        ((analyticAt_spatialReducedMetric 0 k j).fun_mul (hdV i k))).fun_add
        ((analyticAt_spatialReducedMetric 0 i k).fun_mul (hdV j k)))
  have hInv := analyticAt_inv_spatialReducedMetric 0 hd.ne'
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact analyticAt_const
  · change AnalyticAt ℝ (fun z =>
      ((Real.sqrt (h z).det / c.gamma) •
        ((h z)⁻¹ * K z * (h z)⁻¹ - dot3 (h z)⁻¹ (K z) • (h z)⁻¹)) i j) 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, dot3, div_eq_mul_inv]
    apply (hRoot.fun_mul analyticAt_const).fun_mul
    refine (Finset.analyticAt_fun_sum _ fun b _ =>
      (Finset.analyticAt_fun_sum _ fun a _ => (hInv i a).fun_mul (hK a b)).fun_mul (hInv b j)).sub ?_
    exact (Finset.analyticAt_fun_sum _ fun a _ =>
      Finset.analyticAt_fun_sum _ fun b _ => (hInv a b).fun_mul (hK a b)).fun_mul (hInv i j)
  · exact (hRoot.fun_div hN hN0.ne').fun_mul
      (analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun j _ => (hV j).fun_mul analyticAt_const))
  · exact analyticAt_const
  · exact ((ContinuousLinearMap.apply ℝ ℝ (r i.succ)).analyticAt _).comp hN.fderiv
  · exact hdV i j

/-- The analytic scalar coefficient of each individual reduced rate. -/
def developedRateCoefficient (c : Constants) (i : RateIndex) (j : ReducedRate)
    (z : ReducedComponent → ℝ) : ℝ :=
  (developedDensityRates c z (fun k a => (Pi.single j 1 : ReducedRate → ℝ) (k,a))).entry i

theorem analyticAt_developedRateCoefficient (c : Constants) (i : RateIndex) (j : ReducedRate) :
    AnalyticAt ℝ (developedRateCoefficient c i j) 0 :=
  analyticAt_developedRate c _ i

/-- Linear reconstruction of the ADM rate slots from the covariant first jet. -/
def developedRateLinear (c : Constants) (z : ReducedComponent → ℝ) :
    RateIndex → (ReducedRate → ℝ) →L[ℝ] ℝ :=
  let H := developedDensityValues z
  let N := ADM.blockLapse (reducedMetric z)
  let h := H.metric
  let V := H.shift
  let read (k : Index) (j : ReducedComponent) : (ReducedRate → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (k,j)
  let row (k : Index) : (ReducedRate → ℝ) →L[ℝ] (ReducedComponent → ℝ) :=
    ContinuousLinearMap.pi (read k)
  let dV (i j : Axis) := (fderiv ℝ (fun v => shiftOf (reducedMetric v) j) z).comp (row i.succ)
  let K (i j : Axis) :=
    (2 * N)⁻¹ • (read 0 (.inl (i.succ,j.succ)) -
      ∑ k, (V k • read k.succ (.inl (i.succ,j.succ)) +
        h k j • dV i k + h i k • dV j k))
  let hinv := h⁻¹
  fun slot => match slot with
  | .inl (k,i,j) => read k.succ (.inl (i.succ,j.succ))
  | .inr (.inl (i,j)) => (Real.sqrt h.det / c.gamma) •
      ((∑ b : Axis, hinv b j • (∑ a : Axis, hinv i a • K a b)) -
        hinv i j • (∑ a : Axis, ∑ b : Axis, hinv a b • K a b))
  | .inr (.inr (.inl _)) => (Real.sqrt h.det / N) •
      (read 0 (.inr ()) - ∑ i : Axis, V i • read i.succ (.inr ()))
  | .inr (.inr (.inr (.inl i))) => read i.succ (.inr ())
  | .inr (.inr (.inr (.inr (.inl i)))) =>
      (fderiv ℝ (fun v => ADM.blockLapse (reducedMetric v)) z).comp (row i.succ)
  | .inr (.inr (.inr (.inr (.inr (i,j))))) => dV i j

theorem developedRateLinear_apply (c : Constants) (z : ReducedComponent → ℝ)
    (i : RateIndex) (g : ReducedRate → ℝ) :
    developedRateLinear c z i g = (developedDensityRates c z (fun k j => g (k,j))).entry i := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · rfl
  · simp only [developedRateLinear, developedDensityRates, DensityRates.entry,
      _root_.smul_apply, _root_.sub_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, _root_.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, dot3, smul_eq_mul,
      div_eq_mul_inv, mul_comm]
    rfl
  · simp only [developedRateLinear, developedDensityRates, DensityRates.entry,
      _root_.smul_apply, _root_.sub_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  · rfl
  · rfl
  · rfl

theorem developedDensityRates_entry_expand (c : Constants) (z : ReducedComponent → ℝ)
    (r : Index → ReducedComponent → ℝ) (i : RateIndex) :
    (developedDensityRates c z r).entry i =
      ∑ j : ReducedRate, developedRateCoefficient c i j z * r j.1 j.2 := by
  let L := developedRateLinear c z i
  have hBasis : (fun j : ReducedRate => r j.1 j.2) =
      ∑ j : ReducedRate, r j.1 j.2 • (Pi.single j 1 : ReducedRate → ℝ) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne (Ne.symm ha)]
    · simp
  have hEq : (developedDensityRates c z r).entry i = L (fun j => r j.1 j.2) :=
    (developedRateLinear_apply c z i (fun j => r j.1 j.2)).symm
  rw [hEq, hBasis, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    exact developedRateLinear_apply c z i (Pi.single j 1)

end QG.Scalar.Geometry.AuxiliaryPrice
