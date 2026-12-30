import QG.Scalar.Fields.Peierls.WaitParameterDerivative
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent
import QG.Scalar.Geometry.Flow.MetricTTPath
import QG.Scalar.Geometry.Dirichlet.StationaryGauge

/-! Time derivatives of the exact flat spatial chart satisfy the flat gauge. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Geometry.Hamiltonian
open QG.Geometry (Fields traceFree longitudinal divergence)
open private longitudinal_trace from QG.Scalar.Geometry.Dirichlet.StationaryGauge

/-- The actual canonical trace vanishes on any smooth chart slice. -/
theorem canonical_chart_momentum_trace (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (a : Aux) (r : Space3) :
    ((Energy.data y).momentum c (Energy.potentials a) r).trace = 0 := by
  have he (i : Axis) : (Energy.data y).momentum c (Energy.potentials a) r i i =
      velocity y (tt i i) r / c.kappa + longitudinal a.1.2 i i r := by
    simp only [Fields.momentum, Matrix.of_apply, Energy.data, Energy.potentials, longitudinal, divergence]
    ring
  simp only [Matrix.trace,Matrix.diag_apply,he]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, (free_transverse hy).2.2.1 r, zero_div, zero_add]
  exact longitudinal_trace a.1.2 r

/-- The trace-free metric in the exact spatial chart has zero flat divergence. -/
theorem canonical_chart_metric_div (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (a : Aux) (i : Axis) (r : Space3) :
    (∑ j, partialD (fun x => traceFree (spatialMetric c y a x) i j) j r) = 0 := by
  simp_rw [traceFree_spatialMetric hy, (Energy.tensor_fields_symm hy i _).1]
  have hD (j : Axis) : partialD (fun x => c.kappa * position y (tt j i) x) j r =
      c.kappa * partialD (position y (tt j i)) j r := by
    unfold partialD
    rw [fderiv_const_mul ((Energy.position_smooth hy (tt j i)).differentiable (by decide) r)]
    rfl
  simp_rw [hD]
  rw [← Finset.mul_sum, (free_transverse hy).2.1 i r, mul_zero]

/-- When the exact flat gauge holds for nearby times, the ordinary time
derivatives of the metric and momentum satisfy its linear conditions.
Only pointwise spacetime regularity near the target slice is needed. -/
theorem tangentToGauge_of_timeRate {H P : Four → Mat3} {t : ℝ}
    (hH : ∀ (r : Space3) (i j : Axis), ContDiffAt ℝ 2 (fun q => H q i j) (t,r))
    (hP : ∀ (r : Space3) (i j : Axis), DifferentiableAt ℝ (fun q => P q i j) (t,r))
    (hTrace : ∀ᶠ τ in 𝓝 t, ∀ r, (P (τ,r)).trace = 0)
    (hDiv : ∀ᶠ τ in 𝓝 t, ∀ i r,
      (∑ j, partialD (fun x => traceFree (H (τ,x)) i j) j r) = 0) :
    TangentToGauge (fun r =>
      ⟨Matrix.of (fun i j => d4 (fun q => H q i j) 0 (t,r)),
        Matrix.of (fun i j => d4 (fun q => P q i j) 0 (t,r)),0,0⟩) := by
  let A (r : Space3) : Mat3 := Matrix.of (fun i j => d4 (fun q => H q i j) 0 (t,r))
  let B (r : Space3) : Mat3 := Matrix.of (fun i j => d4 (fun q => P q i j) 0 (t,r))
  have hTime {f : Four → ℝ} {r : Space3} (hf : DifferentiableAt ℝ f (t,r)) :
      HasDerivAt (fun τ => f (τ,r)) (d4 f 0 (t,r)) t := by
    rw [d4_time hf]
    exact ((hf.comp t (differentiableAt_id.prodMk (differentiableAt_const r))).hasDerivAt)
  constructor
  · intro r
    change (B r).trace = 0
    have hd : HasDerivAt (fun τ => (P (τ,r)).trace) (B r).trace t :=
      HasDerivAt.fun_sum fun i _ => hTime (hP r i i)
    exact hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (hTrace.mono fun τ h => h r))
  · intro i r
    let F (j : Axis) (z : ℝ × Four) := traceFree (H (t + z.1,z.2.2)) i j
    let G (j : Axis) (q : Four) := traceFree (A q.2) i j
    have hF (j : Axis) : ContDiffAt ℝ 2 (F j) (0,(t,r)) := by
      have hc : ContDiffAt ℝ 2 (fun z : ℝ × Four => (t + z.1,z.2.2)) (0,(t,r)) :=
        (contDiffAt_const.add contDiffAt_fst).prodMk (contDiffAt_snd.comp _ contDiffAt_snd)
      have he (a b : Axis) :
          ContDiffAt ℝ 2 (fun z : ℝ × Four => H (t + z.1,z.2.2) a b) (0,(t,r)) := by
        have h₀ : ContDiffAt ℝ 2 (fun q => H q a b) (t + (0 : ℝ),r) := by
          simpa only [add_zero] using hH r a b
        exact h₀.comp (0,(t,r)) hc
      exact (he i j).sub ((contDiffAt_const.mul (ContDiffAt.sum fun k _ => he k k)).div_const 3)
    have hJet (j : Axis) (q : Four) : HasDerivAt (fun τ => F j (τ,q)) (G j q) 0 := by
      have ha (a b : Axis) : HasDerivAt (fun τ : ℝ => H (t + τ,q.2) a b) (A q.2 a b) 0 := by
        have hc : HasDerivAt (fun τ : ℝ => t + τ) 1 0 := (hasDerivAt_id' 0).const_add t
        change HasDerivAt (fun τ : ℝ => H (t + τ,q.2) a b) (d4 (fun p => H p a b) 0 (t,q.2)) 0
        simpa only [mul_one,Function.comp_def] using
          (hTime ((hH q.2 a b).differentiableAt (by norm_num))).comp_of_eq 0 hc (by simp)
      exact (ha i j).fun_sub
        (((HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset Axis)) =>
          ha k k).const_mul (kr i j)).div_const 3)
    have hCoord (j : Axis) := hasDerivAt_d4_of_family (hF j) (.of_forall (hJet j)) j.succ
    have hSum := HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun j _ => hCoord j
    have hEq (j : Axis) : d4 (G j) j.succ (t,r) =
        partialD (fun x => traceFree (A x) i j) j r := by
      have hg (a b : Axis) : ContDiffAt ℝ 1 (fun q => A q.2 a b) (t,r) := by
        have hc := ((hH r a b).fderiv_right (m := 1) (by norm_num)).clm_apply
          (contDiffAt_const (c := unit4 0))
        exact hc.comp (t,r) (contDiffAt_const.prodMk contDiffAt_snd)
      have hc : ContDiffAt ℝ 1 (G j) (t,r) :=
        (hg i j).sub ((contDiffAt_const.mul (ContDiffAt.sum fun k _ => hg k k)).div_const 3)
      exact d4_space (hc.differentiableAt one_ne_zero) j
    have hZero : ∀ᶠ τ : ℝ in 𝓝 0, (∑ j, d4 (fun q => F j (τ,q)) j.succ (t,r)) = 0 := by
      have hT : Tendsto (fun τ : ℝ => t + τ) (𝓝 0) (𝓝 t) := by
        have hc : Continuous (fun τ : ℝ => t + τ) := continuous_const.add continuous_id
        have hd : Tendsto (fun τ : ℝ => t + τ) (𝓝 0) (𝓝 (t + 0)) := hc.continuousAt
        simpa only [add_zero] using hd
      have hLocal : ∀ᶠ τ : ℝ in 𝓝 0, ∀ j, ContDiffAt ℝ 2 (F j) (τ,(t,r)) := by
        rw [eventually_all]
        intro j
        exact (continuous_id.prodMk continuous_const).continuousAt.eventually ((hF j).eventually (by simp))
      filter_upwards [hT.eventually hDiv,hLocal] with τ hτ hD
      have he (j : Axis) : d4 (fun q => F j (τ,q)) j.succ (t,r) =
          partialD (fun x => traceFree (H (t+τ,x)) i j) j r := by
        have hC := (hD j).comp (t,r) (contDiffAt_const.prodMk contDiffAt_id)
        exact d4_space (hC.differentiableAt (by norm_num)) j
      simp only [he,hτ i r]
    simpa only [hEq] using
      hSum.unique ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hZero)

end QG.Scalar.Fields
