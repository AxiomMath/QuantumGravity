import QG.Scalar.Geometry.CalibrationNative.NativeLowScalarCurrentBound

/-! Physical Lebesgue (L^2) prices of the flat-subtracted ADM scalar current. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH QG.Canonical QG.Geometry QG.Geometry.Hamiltonian Dirichlet
open private inverseReal_tendsto_cocompact from QG.Scalar.Geometry.ForwardRates.PositionInput
open private exists_norm_bound_of_cobounded_end from QG.Scalar.Geometry.MassVariation.MassRayCentreValues
open private scalar_rates_l2_bound from QG.Scalar.Geometry.CalibrationNative.NativeLowScalarCurrentBound

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

/-- Physical coefficient of the velocity in the configuration correction. -/
def scalarLapseCoefficient (y : Amp) (a : Aux) (x : Space3) : ℝ :=
  (1 + a.2.1 x) / Real.sqrt (((Energy.data y).metric units (Energy.potentials a)) x).det - 1

/-- The inverse metric density in the momentum current, with the free
Euclidean entry subtracted. -/
def scalarCurrentCoefficient (y : Amp) (a : Aux) (i j : Axis) (x : Space3) : ℝ :=
  (1 + a.2.1 x) * densInv ((Energy.data y).metric units (Energy.potentials a)) x i j - kr i j

private theorem scalarConfigurationCorrection_eq (y : Amp) (a : Aux) (x : Space3) :
    scalarConfigurationCorrection units y a x =
      scalarLapseCoefficient y a x * velocity y sc x +
        ∑ i, a.2.2 i x * partialD (position y sc) i x := by
  simp [scalarConfigurationCorrection, generator, scalarLapseCoefficient, Energy.data]
  ring

private theorem scalarMomentumCurrentCorrection_eq (y : Amp) (a : Aux) (i : Axis) (x : Space3) :
    scalarMomentumCurrentCorrection units y a i x =
      a.2.2 i x * velocity y sc x +
        ∑ j, scalarCurrentCoefficient y a i j x * partialD (position y sc) j x := by
  simp only [scalarMomentumCurrentCorrection, scalarFlow, scalarCurrentCoefficient, Energy.data,
    Pi.add_apply, Pi.one_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [show (∑ j, kr i j * partialD (position y sc) j x) = partialD (position y sc) i x by
    simp [kr, ite_mul]]
  ring

private theorem lpNorm_scalar_products {P : Function3} {G : Vector3}
    {b : Function3} {d : Vector3} {C B : ℝ} (hC : 0 ≤ C)
    (hb : AEStronglyMeasurable b volume) (hd : ∀ i, AEStronglyMeasurable (d i) volume)
    (hbPrice : ∀ x, |b x| ≤ C) (hdPrice : ∀ i x, |d i x| ≤ C)
    (hP : MemLp P 2 volume ∧ lpNorm P 2 volume ≤ B)
    (hG : ∀ i, MemLp (G i) 2 volume ∧ lpNorm (G i) 2 volume ≤ B) :
    let F (x : Space3) := b x * P x + ∑ i, d i x * G i x
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤ 4 * C * B := by
  intro F
  let M (x : Space3) := C * (‖P x‖ + ∑ i, ‖G i x‖)
  have hMeas : AEStronglyMeasurable F volume := (hb.mul hP.1.aestronglyMeasurable).add
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hd i).mul (hG i).1.aestronglyMeasurable)
  have hSum : MemLp (fun x => ∑ i, ‖G i x‖) 2 volume :=
    memLp_finsetSum _ fun i _ => (hG i).1.norm
  have hM : MemLp M 2 volume := (hP.1.norm.add hSum).const_mul C
  have hPoint (x : Space3) : ‖F x‖ ≤ M x := by
    simp only [F, M, mul_add, Finset.mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · rw [norm_mul, Real.norm_eq_abs (b x)]
      exact mul_le_mul_of_nonneg_right (hbPrice x) (norm_nonneg _)
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Real.norm_eq_abs (d i x)]
      exact mul_le_mul_of_nonneg_right (hdPrice i x) (norm_nonneg _)
  refine ⟨hM.mono' hMeas (.of_forall hPoint), (lpNorm_mono_real hM hPoint).trans ?_⟩
  change lpNorm (C • ((fun x => ‖P x‖) + fun x => ∑ i, ‖G i x‖)) 2 volume ≤ _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC, show 4 * C * B = C * (4 * B) by ring]
  refine mul_le_mul_of_nonneg_left ((lpNorm_add_le hP.1.norm (by norm_num)).trans ?_) hC
  rw [lpNorm_norm hP.1.aestronglyMeasurable]
  have hSumPrice : lpNorm (fun x => ∑ i, ‖G i x‖) 2 volume ≤ 3 * B := by
    rw [show (fun x => ∑ i, ‖G i x‖) = (∑ i : Axis, fun x => ‖G i x‖) by
      ext x
      rw [Finset.sum_apply]]
    refine (lpNorm_sum_le (fun i _ => (hG i).1.norm) (by norm_num)).trans ?_
    calc
      _ ≤ ∑ _ : Axis, B := Finset.sum_le_sum fun i _ => by
        rw [lpNorm_norm (hG i).1.aestronglyMeasurable]
        exact (hG i).2
      _ = _ := by simp [Axis, nsmul_eq_mul]
  linarith

/-- One common coefficient bound controls the configuration correction
and each current component in physical Lebesgue (L^2). This applies
to a stationary base with tensor components. -/
theorem scalar_current_l2_of_coefficient_bound {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) {C : ℝ} (hC : 0 ≤ C)
    (hL : Continuous (scalarLapseCoefficient y a))
    (hM : ∀ i j, Continuous (scalarCurrentCoefficient y a i j))
    (hβ : ∀ i, Continuous (a.2.2 i))
    (hLPrice : ∀ x, |scalarLapseCoefficient y a x| ≤ C)
    (hMPrice : ∀ i j x, |scalarCurrentCoefficient y a i j x| ≤ C)
    (hβPrice : ∀ i x, |a.2.2 i x| ≤ C) :
    let B := 8 * C * lpNorm (fun k => y k sc) 2 volume
    (MemLp (scalarConfigurationCorrection units y a) 2 volume ∧
      lpNorm (scalarConfigurationCorrection units y a) 2 volume ≤ B) ∧
      ∀ i, MemLp (scalarMomentumCurrentCorrection units y a i) 2 volume ∧
        lpNorm (scalarMomentumCurrentCorrection units y a i) 2 volume ≤ B := by
  intro B
  let K := 2 * lpNorm (fun k => y k sc) 2 volume
  have hEq : 4 * C * K = B := by dsimp [K,B]; ring
  have hFree := scalar_rates_l2_bound hy
  constructor
  · rw [show scalarConfigurationCorrection units y a =
        (fun x => scalarLapseCoefficient y a x * velocity y sc x +
          ∑ i, a.2.2 i x * partialD (position y sc) i x) from
      funext (scalarConfigurationCorrection_eq y a)]
    rw [← hEq]
    exact lpNorm_scalar_products hC hL.aestronglyMeasurable
      (fun i => (hβ i).aestronglyMeasurable) hLPrice hβPrice hFree.1 hFree.2
  · intro i
    rw [show scalarMomentumCurrentCorrection units y a i =
        (fun x => a.2.2 i x * velocity y sc x +
          ∑ j, scalarCurrentCoefficient y a i j x * partialD (position y sc) j x) from
      funext (scalarMomentumCurrentCorrection_eq y a i)]
    rw [← hEq]
    exact lpNorm_scalar_products hC (hβ i).aestronglyMeasurable
      (fun j => (hM i j).aestronglyMeasurable) (hβPrice i) (hMPrice i) hFree.1 hFree.2

/-- The coefficients in the physical current are globally bounded on
each smooth stationary Einstein slice. The metric has a positive
determinant everywhere and tends to the Euclidean metric at infinity. -/
theorem stationary_scalar_current_coefficient_bound {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hStat : Energy.Stationary units y 0 a) :
    Continuous (scalarLapseCoefficient y a) ∧
      (∀ i j, Continuous (scalarCurrentCoefficient y a i j)) ∧
      (∀ i, Continuous (a.2.2 i)) ∧
      ∃ C ≥ (0 : ℝ),
        (∀ x, |scalarLapseCoefficient y a x| ≤ C) ∧
        (∀ i j x, |scalarCurrentCoefficient y a i j x| ≤ C) ∧
        ∀ i x, |a.2.2 i x| ≤ C := by
  let h := (Energy.data y).metric units (Energy.potentials a)
  let N (x : Space3) := 1 + a.2.1 x
  have hr := Energy.regularPoint_of_stationary hStat hy
  have hDet (x : Space3) : 0 < (h x).det := (hr.positive x).det_pos
  have hH : Continuous h := continuous_matrix fun i j => (hr.metric i j).continuous
  have hN : Continuous N := continuous_const.add ((hr.n).continuous)
  have hShift (i : Axis) : Continuous (a.2.2 i) := (hr.v i).continuous
  have hAux (l : AuxiliarySlot) :
      Tendsto (auxiliarySlot a l) (Bornology.cobounded Space3) (𝓝 0) :=
    (hStat.regular _ (auxiliarySlot_mem a l)).2.1
  have hHend : Tendsto h (Bornology.cobounded Space3) (𝓝 (1 : Mat3)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hY : Tendsto (position y (tt i j)) (Bornology.cobounded Space3) (𝓝 0) := by
      rw [Metric.cobounded_eq_cocompact]
      exact inverseReal_tendsto_cocompact _
    have hm : (1 : Mat3) i j = kr i j := by simp [kr, Matrix.one_apply]
    rw [hm]
    change Tendsto (fun x => (1 + a.1.1 x) * kr i j + units.kappa * position y (tt i j) x)
      (Bornology.cobounded Space3) (𝓝 (kr i j))
    simpa only [auxiliarySlot, add_zero, one_mul, mul_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add (hAux (false, none))).mul_const (kr i j)).add
        (hY.const_mul units.kappa)
  have hNend : Tendsto N (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [N, auxiliarySlot, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hAux (true, none))
  let D (x : Space3) := Real.sqrt (h x).det
  have hD : Continuous D := Real.continuous_sqrt.comp hH.matrix_det
  have hDend : Tendsto D (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [D, Function.comp_def, id_eq, Matrix.det_one, Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt (x := (1 : Mat3).det)).tendsto.comp
        ((continuous_id.matrix_det.continuousAt (x := (1 : Mat3))).tendsto.comp hHend)
  have hInvAt (T : Mat3) (hT : T.det ≠ 0) : ContinuousAt (fun M : Mat3 => M⁻¹) T := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hT
  have hInv : Continuous (fun x => (h x)⁻¹) :=
    continuous_iff_continuousAt.mpr fun x => (hInvAt (h x) (hDet x).ne').comp hH.continuousAt
  have hInvEnd : Tendsto (fun x => (h x)⁻¹) (Bornology.cobounded Space3) (𝓝 (1 : Mat3)) := by
    simpa only [Function.comp_def, inv_one] using (hInvAt 1 (by simp)).tendsto.comp hHend
  have hL : Continuous (scalarLapseCoefficient y a) :=
    (hN.div hD fun x => (Real.sqrt_pos.mpr (hDet x)).ne').sub continuous_const
  have hLend : Tendsto (scalarLapseCoefficient y a) (Bornology.cobounded Space3) (𝓝 0) := by
    change Tendsto (fun x => N x / D x - 1) _ _
    simpa only [Pi.div_apply, Pi.sub_apply, div_one, sub_self] using
      (hNend.div hDend one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hM (i j : Axis) : Continuous (scalarCurrentCoefficient y a i j) := by
    change Continuous (fun x => N x * (D x * (h x)⁻¹ i j) - kr i j)
    exact (hN.mul (hD.mul (hInv.matrix_elem i j))).sub continuous_const
  have hMend (i j : Axis) : Tendsto (scalarCurrentCoefficient y a i j)
      (Bornology.cobounded Space3) (𝓝 0) := by
    change Tendsto (fun x => N x * (D x * (h x)⁻¹ i j) - kr i j) _ _
    have hEval : Continuous (fun M : Mat3 => M i j) := continuous_id.matrix_elem i j
    have he := hEval.continuousAt.tendsto.comp hInvEnd
    have he' : Tendsto (fun x => (h x)⁻¹ i j) (Bornology.cobounded Space3) (𝓝 (kr i j)) := by
      simpa only [Function.comp_def, Matrix.one_apply, kr] using he
    simpa only [Pi.mul_apply, Pi.sub_apply, one_mul, sub_self] using
      (hNend.mul (hDend.mul he')).sub (tendsto_const_nhds (x := kr i j))
  obtain ⟨L,hBoundL⟩ := exists_norm_bound_of_cobounded_end hL hLend
  have hBoundM (i j : Axis) := exists_norm_bound_of_cobounded_end (hM i j) (hMend i j)
  have hBoundShift (i : Axis) :
      ∃ B, ∀ x, ‖a.2.2 i x‖ ≤ B := exists_norm_bound_of_cobounded_end (hShift i) (hAux (true,some i))
  choose B hB using hBoundM
  choose K hK using hBoundShift
  let C := |L| + ∑ ij : Axis × Axis, |B ij.1 ij.2| + ∑ i, |K i|
  have hm : 0 ≤ ∑ ij : Axis × Axis, |B ij.1 ij.2| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ ∑ i, |K i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨hL,hM,hShift,C,by dsimp [C]; positivity,?_,?_,?_⟩
  · intro x
    exact (hBoundL x).trans (by dsimp [C]; linarith [le_abs_self L])
  · intro i j x
    have hh : |B i j| ≤ ∑ ij : Axis × Axis, |B ij.1 ij.2| :=
      Finset.single_le_sum (f := fun ij : Axis × Axis => |B ij.1 ij.2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j))
    exact (hB i j x).trans ((le_abs_self _).trans (hh.trans (by dsimp [C]; linarith [abs_nonneg L])))
  · intro i x
    have hh : |K i| ≤ ∑ j, |K j| :=
      Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact (hK i x).trans ((le_abs_self _).trans (hh.trans (by dsimp [C]; linarith [abs_nonneg L])))

/-- Stationarity on the installed Einstein slice supplies integrability
of all four physical current terms at once. -/
theorem stationary_scalar_current_memLp {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hStat : Energy.Stationary units y 0 a) :
    MemLp (scalarConfigurationCorrection units y a) 2 volume ∧
      ∀ i, MemLp (scalarMomentumCurrentCorrection units y a i) 2 volume := by
  obtain ⟨hL,hM,hShift,C,hC,hLC,hMC,hVC⟩ := stationary_scalar_current_coefficient_bound hy hStat
  obtain ⟨⟨hU,_⟩,hV⟩ := scalar_current_l2_of_coefficient_bound hy hC hL hM hShift hLC hMC hVC
  exact ⟨hU, fun i => (hV i).1⟩

end QG.Scalar.Geometry
