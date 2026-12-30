import QG.Scalar.Geometry.CalibrationNative.NativePreparedMixedAction
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactResidual

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private regularPoint_of_auxiliary_two from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
open private phaseSixAuxiliary_zero from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual
open private exists_uniform_pos_of_cobounded_end from QG.Scalar.Geometry.MassVariation.MassRayMargin

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- One order-six radius keeps the spatial metric positive at every
radial entrance. Lapse positivity can then be checked locally. -/
theorem continuation_phaseSix_regular_ball_of_lapse
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} :
    ∃ r > (0 : ℝ), ∀ (A : Canonical.BH.Continuation g J) (t : ℝ) (Y : Amp) (z : StrongPhaseSixParameter), ‖z‖ < r →
      SmoothEnergy Y → coordinates 6 (A.y t) + z.1 = coordinates 6 Y →
      (∀ x, 0 < 1 + (phaseSixAuxiliary (A.a t) z).2.1 x) →
      Energy.RegularPoint units Y (phaseSixAuxiliary (A.a t) z) ∧
      ∀ f ∈ auxFields (phaseSixAuxiliary (A.a t) z), ContDiff ℝ 2 f := by
  obtain ⟨C, hC, hvalue⟩ := phaseSix_physical_values_difference_le
  obtain ⟨d, hd, hmetric⟩ := small_metric_bounds
  refine ⟨d / (C+1), div_pos hd (by positivity), fun A t Y z hz hY hcoord hLapse => ?_⟩
  obtain ⟨hScalar,hy,_,hφ,_,hstat,_⟩ := A.lift t
  have hf (q : AuxiliarySlot) := hstat.regular _ (auxiliarySlot_mem _ q)
  let ψ (x : Space3) := conf (A.D t) ‖x‖
  have hψ (x : Space3) : 1 ≤ ψ x :=
    regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x
  obtain ⟨hCentreMetric,_,_,_⟩ := conformal_stationary_geometry hstat hScalar
    (fun x => (hφ x).1) (fun x => Real.sqrt_nonneg _)
  let b := phaseSixAuxiliary (A.a t) z
  have hSmall : C * ‖z‖ < d := by
    calc
      C * ‖z‖ ≤ (C + 1) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < d := by
        rw [mul_comm]
        exact (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hz
  have hRef : coordinates 6 (A.y t) + (0 : StrongPhaseSixParameter).1 =
      coordinates 6 (A.y t) := by simp
  have hNear (x : Space3) :
      ‖(baseDensityValues units Y b x).coords -
        (baseDensityValues units (A.y t) (A.a t) x).coords‖ < d := by
    have h := hvalue hy hY hy (continuation_centre_value_spatialJetMemLp A t) z 0 hcoord hRef x
    rw [phaseSixAuxiliary_zero, sub_zero] at h
    exact h.trans_lt hSmall
  have hSmooth : ∀ f ∈ auxFields b, ContDiff ℝ 2 f := by
    intro f hf'
    obtain ⟨q, rfl⟩ := mem_auxFields_iff.mp hf'
    change ContDiff ℝ 2 (auxiliarySlot (phaseSixAuxiliary (A.a t) z) q)
    rw [phaseSixAuxiliary_slot]
    exact ((hf q).1 2).add (nativeAuxiliaryIncrement_dirichlet z.2 q).1
  refine ⟨regularPoint_of_auxiliary_two hY hSmooth (fun x => ?_), hSmooth⟩
  let V := (baseDensityValues units Y b x).coords -
    (baseDensityValues units (A.y t) (A.a t) x).coords
  let M := spatialMetric units Y b x
  let N : Mat3 := (ψ x ^ 4)⁻¹ • M
  have hp : 0 < ψ x ^ 4 := pow_pos (zero_lt_one.trans_le (hψ x)) 4
  have hLower : 1 ≤ ψ x ^ 4 := one_le_pow₀ (hψ x)
  have hP : spatialMetric units (A.y t) (A.a t) x = (ψ x ^ 4) • (1 : Mat3) := by
    rw [hCentreMetric]
    rfl
  have hSym : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [M, spatialMetric, Matrix.of_apply]
    rw [(Energy.tensor_fields_symm hY i j).1, show kr i j = kr j i by simp [kr, eq_comm]]
  have hn (i j : Axis) : ‖N i j - kr i j‖ < d := by
    have hent : ‖M i j - spatialMetric units (A.y t) (A.a t) x i j‖ < d := by
      change ‖V.1 i j‖ < d
      exact ((norm_le_pi_norm (V.1 i) j).trans
        ((norm_le_pi_norm V.1 i).trans (norm_fst_le V))).trans_lt (hNear x)
    rw [hP, Matrix.smul_apply, Matrix.one_apply, ← kr] at hent
    have heq : N i j - kr i j =
        (ψ x ^ 4)⁻¹ * (M i j - ψ x ^ 4 * kr i j) := by
      change (ψ x ^ 4)⁻¹ * M i j - kr i j = _
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    rw [heq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hp).mpr (hent.trans_le (le_mul_of_one_le_right hd.le hLower))
  have hNm : N.PosDef := by
    have h := (hmetric N (hSym.smul _) hn).1.add
      (Matrix.PosDef.one.smul (by norm_num : 0 < (2 : ℝ)⁻¹))
    simpa only [sub_add_cancel] using h
  constructor
  · simpa only [N, smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using hNm.smul hp
  · exact hLapse x

/-- At a stationary ray endpoint the positive lapse stays positive
under nearby order-six graph increments. -/
private theorem phaseSix_lapse_eventually_positive
    {a b : Aux} {y : Amp} (p : ℝ → Phase) (z : ℝ → AuxiliarySlot → ScalarCompletion 6)
    {s : ℝ} (hz : ContinuousAt z s) (he : phaseSixAuxiliary a (p s,z s) = b)
    (hstat : Energy.Stationary units y 0 b) :
    ∀ᶠ u in 𝓝 s, ∀ x, 0 < 1 + (phaseSixAuxiliary a (p u,z u)).2.1 x := by
  have h := hstat.regular _ (auxiliarySlot_mem b (true,none))
  have hEnd : Tendsto (fun x => 1 + b.2.1 x) (Bornology.cobounded Space3) (𝓝 1) := by
    change Tendsto (fun x => 1 + auxiliarySlot b (true, none) x) _ _
    simpa only [add_zero] using tendsto_const_nhds.add h.2.1
  obtain ⟨l,hl,hmin⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one
    (continuous_const.add (h.1 0).continuous) (fun x => (hstat.margins x).2.1) hEnd
  let q : AuxiliarySlot := (true,none)
  let F (u : ℝ) := dirichletValue 4 (z u q)
  have hF : ContinuousAt F s :=
    (dirichletValue 4).continuous.continuousAt.comp ((continuous_apply q).continuousAt.comp hz)
  have hClose : ∀ᶠ u in 𝓝 s, ‖F u - F s‖ < l := by
    have hT : Tendsto (fun u => ‖F u - F s‖) (𝓝 s) (𝓝 0) := by
      have hc := (hF.sub (continuousAt_const (y := F s))).norm.tendsto
      simpa only [Pi.sub_apply,sub_self,norm_zero] using hc
    exact hT.eventually (Iio_mem_nhds hl)
  filter_upwards [hClose] with u hu x
  have hx := ((F u-F s).norm_coe_le_norm x).trans_lt hu
  rw [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs] at hx
  have heq (v : ℝ) :
      (phaseSixAuxiliary a (p v,z v)).2.1 x = a.2.1 x + F v x := by
    change auxiliarySlot (phaseSixAuxiliary a (p v,z v)) q x = _
    rw [phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
    rfl
  have hs := heq s
  rw [he] at hs
  rw [heq u]
  have hB : l ≤ 1 + b.2.1 x := hmin x
  linarith only [(abs_lt.mp hx).1, hs, hB]

end QG.Scalar.Geometry.Dirichlet
