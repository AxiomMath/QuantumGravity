import QG.Scalar.Integration.Calibration.RegisteredCalibrationBranch
import QG.Geometry.Constraints.CutoffApproximation

/-! Dilation of the exact auxiliary norm used in stationary uniqueness. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Integration

open ScalarModel QG.Geometry QG.Canonical.SmallBranch QG.Scalar.Geometry

private theorem auxiliaryDerivative_dilate (a : Aux) (L : ℝ) (p : AuxCoordinate) :
    derivative (dilatedAux L a) p =
      fun x => (L⁻¹) ^ (p.2.1.val + 1) * derivative a p (L⁻¹ • x) := by
  let pull (f : Function3) : Function3 := fun x => f (L⁻¹ • x)
  have hFields : auxFields (dilatedAux L a) = (auxFields a).map pull := by
    simp [auxFields, dilatedAux, pull]
  unfold derivative
  rw [hFields, List.getElem?_map]
  cases (auxFields a)[p.1.val]? with
  | none =>
      simp
      rfl
  | some f => simpa only [Option.map_some, Option.getD_some, List.length_ofFn, pull]
      using spatial_dilate f (List.ofFn p.2.2) L⁻¹

private theorem auxiliaryLp_norm_sq {f : Function3} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 := by
  rw [Lp.norm_toLp, ← lpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem auxiliaryDerivative_dilate_memLp {a : Aux} {L : ℝ} {p : AuxCoordinate}
    (hL : 0 < L) (hf : MemLp (derivative a p) 2 volume) :
    MemLp (derivative (dilatedAux L a) p) 2 volume := by
  let f := derivative a p
  let g : Function3 := fun x => f (L⁻¹ • x)
  have hm : AEStronglyMeasurable g volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) (inv_ne_zero hL.ne'))
  have hg : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm hm).2
    ((hf.integrable_norm_pow (by decide)).comp_smul (inv_ne_zero hL.ne'))
  rw [auxiliaryDerivative_dilate]
  exact hg.const_mul _

/-- Each derivative scales with its exact order and the spatial
Jacobian in its squared Lebesgue norm. -/
theorem auxiliaryNorm_dilate {a : Aux} (hf : ∀ p, MemLp (derivative a p) 2 volume)
    {L : ℝ} (hL : 0 < L) :
    auxNorm (dilatedAux L a) =
      ∑ p : AuxCoordinate, Real.sqrt ((L⁻¹ ^ (p.2.1.val + 1)) ^ 2 * L ^ 3) * ‖auxCoordinates a p‖ := by
  classical
  unfold auxNorm
  apply Finset.sum_congr rfl
  intro p _
  have hg := auxiliaryDerivative_dilate_memLp hL (hf p)
  rw [auxCoordinates, dite_eq_left hg, auxCoordinates, dite_eq_left (hf p)]
  have hEq : ‖hg.toLp _‖ ^ 2 =
      ((L⁻¹ ^ (p.2.1.val + 1)) ^ 2 * L ^ 3) * ‖(hf p).toLp _‖ ^ 2 := by
    rw [auxiliaryLp_norm_sq hg, auxiliaryLp_norm_sq (hf p)]
    simp_rw [auxiliaryDerivative_dilate, mul_pow, integral_const_mul]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => (derivative a p x) ^ 2)
      hL.le, smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin, mul_assoc]
  have hQ : 0 ≤ (L⁻¹ ^ (p.2.1.val + 1)) ^ 2 * L ^ 3 := by positivity
  calc
    _ = Real.sqrt (‖hg.toLp _‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [hEq, Real.sqrt_mul hQ, Real.sqrt_sq (norm_nonneg _)]

/-- A physical dilation of the original auxiliary preserves membership
in its open stationary uniqueness class for all scales near one. -/
theorem stationaryAux_dilated_eventually {a : Aux} {radius : ℝ}
    (ha : smallAux radius a) :
    ∀ᶠ t : ℝ in 𝓝 0, smallAux radius (dilatedAux (1 + t) a) := by
  let G (L : ℝ) := ∑ p : AuxCoordinate,
    Real.sqrt ((L⁻¹ ^ (p.2.1.val + 1)) ^ 2 * L ^ 3) * ‖auxCoordinates a p‖
  have hInv : ContinuousOn (fun L : ℝ => L⁻¹) (Ioi 0) :=
    continuousOn_id.inv₀ fun _ hL => (mem_Ioi.mp hL).ne'
  have hOn : ContinuousOn G (Ioi 0) := by
    apply continuousOn_finsetSum
    intro p _
    exact (((hInv.pow _).pow 2).mul (continuousOn_id.pow 3)).sqrt.mul continuousOn_const
  have hG : ContinuousAt G 1 :=
    (hOn 1 (mem_Ioi.mpr (show (0 : ℝ) < 1 from zero_lt_one))).continuousAt (Ioi_mem_nhds zero_lt_one)
  have hG₁ : G 1 = auxNorm a := by simp [G, auxNorm]
  have hNear : ∀ᶠ L in 𝓝 (1 : ℝ), G L < radius := hG (gt_mem_nhds (hG₁ ▸ ha.2))
  have hSmall : ∀ᶠ L in 𝓝 (1 : ℝ), smallAux radius (dilatedAux L a) := by
    filter_upwards [hNear, lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with L hG hL
    exact ⟨fun p => auxiliaryDerivative_dilate_memLp hL (ha.1 p),
      (auxiliaryNorm_dilate ha.1 hL).trans_lt hG⟩
  have hc : ContinuousAt (fun t : ℝ => 1 + t) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hD : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 1) := by
    simpa only [add_zero] using hc.tendsto
  exact hD hSmall

open ScalarModel.BH ScalarModel.BH.Composite QG.Canonical.BH.Calibration
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet

/-- The analytic branch already places the actual starting auxiliary in
its uniqueness class. The class therefore supplies the dilated auxiliary
condition for the calibration slope. -/
theorem nativeCalibration_nonzero_of_scaleDerivative
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) (a : ℝ) (E : StationaryEnergy units) {v : Amp}
    (M : Branch (A.y a) (A.a a)) (hLift : M.lift = E.lift)
    (hball : inBall E.radius (A.y a)) (hSmooth : SmoothEnergy (toEnergy units v))
    (hPositive : 0 < E.E (A.y a))
    (hscale : HasDerivAt (fun t : ℝ => coordinates 2 (dilatedEnergy (1 + t) (A.y a)))
      (coordinates 2 (toEnergy units v)) 0) :
    0 < M.energy (A.y a) ∧
      HasDerivAt (M.energy ∘ packet (A.y a) v) (M.energy (A.y a)) 0 := by
  have hBase := M.base
  rw [hLift] at hBase
  have hSmall := E.stationaryBranch.chosen (A.y a) hball (A.lift a).2.1
  rw [← StationaryEnergy.lift, hBase] at hSmall
  exact nativeCalibration_nonzero A a E M hLift hball hSmooth hPositive
    (stationaryAux_dilated_eventually hSmall) hscale

end QG.Scalar.Integration
