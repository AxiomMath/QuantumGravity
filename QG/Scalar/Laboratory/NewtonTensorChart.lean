import QG.Scalar.Laboratory.NewtonInitialRead
import QG.Geometry.Hamiltonian.ProjectedForce
import QG.Geometry.Constraints.Parity

/-! The actual chart slope for the signed TT Newton readout. -/

noncomputable section

open Filter Set
open scoped Asymptotics Topology

namespace QG.Scalar.Laboratory

open ScalarModel
open QG.Geometry (forcePlane forceRay rayCoeff plane_bounds analytic_ray)

variable {c : Constants} {x : Realized c}

private def configReflect : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem tensor_chart_force_even (C : Chart c) (f : Test) (e : TT) :
    let R := forceRay (fun y => C.energy (forcePlane e f y)) (1,0) (0,1)
    (fun a : ℝ => R (-a)) =ᶠ[𝓝 0] R := by
  intro R
  let F (y : ℝ × ℝ) := C.energy (forcePlane e f y)
  let u : ℝ × ℝ := (1,0)
  let v : ℝ × ℝ := (0,1)
  have hF : AnalyticAt ℝ F 0 := (plane_bounds C (forcePlane e f)).energy
  have hFreflect : F ∘ configReflect =ᶠ[𝓝 0] F := by
    filter_upwards [QG.Geometry.smallData_plane (forcePlane e f) C.radii.1] with y hy
    have he : forcePlane e f (configReflect y) = QG.Geometry.Parity.scalar.act (forcePlane e f y) := by
      simp [forcePlane, configReflect, QG.Geometry.Parity.act, neg_smul]
    exact (congrArg C.energy he).trans (QG.Geometry.Parity.scalar.energy C hy)
  have ht : Tendsto (fun a : ℝ => a • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => a • v) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have ht' : Tendsto (fun a : ℝ => (-a) • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => (-a) • v) := continuous_neg.smul continuous_const
    simpa only [neg_zero, zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [ht.eventually hFreflect.eventually_nhds, ht'.eventually hF.eventually_analyticAt]
    with a hEq hA
  have hv : configReflect (a • v) = (-a) • v := by simp [configReflect, v]
  have hu : configReflect u = u := by simp [configReflect, u]
  have hA' : DifferentiableAt ℝ F (configReflect (a • v)) := hv ▸ hA.differentiableAt
  have hC := (hA'.hasFDerivAt.comp (a • v) configReflect.hasFDerivAt).fderiv
  rw [hv] at hC
  change F ∘ configReflect =ᶠ[𝓝 (a • v)] F at hEq
  have h := (hEq.fderiv_eq (𝕜 := ℝ)).symm.trans hC
  change -(fderiv ℝ F ((-a) • v) u) = -(fderiv ℝ F (a • v) u)
  exact congrArg (fun n : ℝ => -n) (by simpa only [ContinuousLinearMap.comp_apply, hu]
    using (congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A u) h).symm)

private theorem tensor_chart_force_coeff (C : Chart c) (f : Test) (e : TT)
    (n : ℕ) (hn : n < 4) :
    rayCoeff n (forceRay (fun y => C.energy (forcePlane e f y)) (1,0) (0,1)) =
      if n = 2 then c.kappa * forcePair f e / 2 else 0 := by
  let F (y : ℝ × ℝ) := C.energy (forcePlane e f y)
  let u : ℝ × ℝ := (1,0)
  let v : ℝ × ℝ := (0,1)
  let R := forceRay F u v
  have hF : AnalyticAt ℝ F 0 := (plane_bounds C (forcePlane e f)).energy
  have hR : AnalyticAt ℝ R 0 := analytic_ray
    (((-ContinuousLinearMap.apply ℝ ℝ u).analyticAt _).comp hF.fderiv) v
  have hEven (k : ℕ) (hk : Odd k) : rayCoeff k R = 0 := by
    have he : (fun a : ℝ => R (a * (-1))) =ᶠ[𝓝 0] R := by
      simpa only [mul_neg, mul_one] using tensor_chart_force_even C f e
    have h := QG.Geometry.rayCoeff_congr k he
    rw [QG.Geometry.rayCoeff_reparam k (-1) hR, hk.neg_one_pow, neg_one_mul] at h
    exact neg_eq_self.mp h
  change rayCoeff n R = _
  interval_cases n
  · have h := QG.Geometry.energy_ray_coeff C (forcePlane e f u) (n := 1) (by decide)
    have he (a : ℝ) : a • forcePlane e f u = forcePlane e f (a • u) := (map_smul _ _ _).symm
    simp_rw [he] at h
    change rayCoeff 1 (fun a => F (a • u)) = _ at h
    rw [QG.Geometry.rayCoeff_one, QG.Geometry.ray_deriv hF] at h
    norm_num at h
    simp [QG.Geometry.rayCoeff_zero, R, forceRay, h]
  · simpa using hEven 1 (by decide)
  · have hp : (![u, v, v] : Fin 3 → ℝ × ℝ) ∘ Equiv.swap 0 2 =
        Fin.snoc (fun _ : Fin 2 => v) u := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def, Fin.snoc]
    have hV := (QG.Geometry.mixed_vertex C (forcePlane e f) u v v e f f
      (by simp [forcePlane, u]) (by simp [forcePlane, v]) (by simp [forcePlane, v])).2
    change rayCoeff 2 (forceRay F u v) = _
    rw [rayCoeff, QG.Geometry.forceRay_deriv hF, ← hp, hF.contDiffAt.iteratedFDeriv_comp_perm, hV]
    norm_num [forcePair]
  · simpa using hEven 3 (by decide)

private theorem tensor_chart_force_remainder (C : Chart c) (f : Test) (e : TT) :
    (fun a : ℝ => forceRay (fun y => C.energy (forcePlane e f y)) (1,0) (0,1) a -
      (c.kappa * forcePair f e / 2) * a^2) =O[𝓝 0] (fun a : ℝ => a^4) := by
  let F (y : ℝ × ℝ) := C.energy (forcePlane e f y)
  let u : ℝ × ℝ := (1,0)
  let v : ℝ × ℝ := (0,1)
  let R := forceRay F u v
  have hF : AnalyticAt ℝ F 0 := (plane_bounds C (forcePlane e f)).energy
  have hR : AnalyticAt ℝ R 0 := analytic_ray
    (((-ContinuousLinearMap.apply ℝ ℝ u).analyticAt _).comp hF.fderiv) v
  have hP (a : ℝ) : (FormalMultilinearSeries.ofScalars ℝ (fun n => rayCoeff n R)).partialSum 4 a =
      (c.kappa * forcePair f e / 2) * a^2 := by
    simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
    norm_num [Finset.sum_range_succ, R, F, u, v, tensor_chart_force_coeff C f e]
  have h := hR.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 4
  change (fun a => R (0 + a) - (FormalMultilinearSeries.ofScalars ℝ
    (fun n => rayCoeff n R)).partialSum 4 a) =O[𝓝 0] (fun a => ‖a‖^4) at h
  simpa only [zero_add, hP, ← norm_pow, Asymptotics.isBigO_norm_right] using h

private theorem tensor_chart_force_eq (C : Chart c) (f : Test) (e : TT) :
    ∀ᶠ a : ℝ in 𝓝 0,
      forceRay (fun y => C.energy (forcePlane e f y)) (1,0) (0,1) a =
        deriv (fun s : ℝ => C.energy (a • configPulse f + s • ((-e,0),0))) 0 := by
  let F (y : ℝ × ℝ) := C.energy (forcePlane e f y)
  let u : ℝ × ℝ := (1,0)
  let v : ℝ × ℝ := (0,1)
  have hF : AnalyticAt ℝ F 0 := (plane_bounds C (forcePlane e f)).energy
  have ht : Tendsto (fun a : ℝ => a • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => a • v) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [ht.eventually hF.eventually_analyticAt] with a ha
  have hline : HasDerivAt (fun s : ℝ => a • v + s • (-u)) (-u) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (-u)).const_add (a • v)
  have hD := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have he (s : ℝ) : F (a • v + s • (-u)) = C.energy (a • configPulse f + s • ((-e,0),0)) := by
    simp [F, forcePlane, u, v, configPulse, smul_neg, ← neg_smul]
    rfl
  have hD' : HasDerivAt (fun s : ℝ => F (a • v + s • (-u))) (-(fderiv ℝ F (a • v) u)) 0 := by
    simpa only [Function.comp_def, map_neg] using hD
  simp_rw [he] at hD'
  exact hD'.deriv.symm

/-- The signed tensor chart derivative has the positive prescribed quadratic
coefficient, with a fourth-order remainder in the load amplitude. -/
theorem tensorNewton_chartSlope (C : Chart c) (f : Test) (e : TT) :
    ∃ K > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      |deriv (fun s : ℝ => C.energy (a • configPulse f + s • ((-e,0),0))) 0 -
        (c.kappa * forcePair f e / 2) * a^2| ≤ K * a^4 := by
  obtain ⟨K, hK, h⟩ := Asymptotics.isBigO_iff'.mp (tensor_chart_force_remainder C f e)
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  refine ⟨K, hK, ?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    (tensor_chart_force_eq C f e).filter_mono nhdsWithin_le_nhds, hp] with a ha he hap
  simpa only [he, Real.norm_eq_abs, abs_of_pos (pow_pos hap _)] using ha

end QG.Scalar.Laboratory
