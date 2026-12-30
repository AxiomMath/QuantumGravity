import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferHamiltonianReadout
import QG.Scalar.Geometry.Spacetime.ADMDerivatives

/-! Read the time derivative of the spacetime gauge data from the
Hamiltonian metric and momentum rates on the embedded slice. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 4500
set_option maxHeartbeats 2100000

theorem gaugeData_hasDerivAt_of_rates {c : Constants} {g : Metric4} {t : ℝ}
    {X : Space3 → Direction}
    (hg : ∀ x (i j : Axis), ContDiffAt ℝ 2 (fun q => g q i.succ j.succ) (t,x))
    (hMetricRate : ∀ x (i j : Axis), d4 (fun q => g q i.succ j.succ) 0 (t,x) = (X x).metric i j)
    (hMomentumRate : ∀ x i j, HasDerivAt (fun s => densitized c g (s,x) i j) ((X x).momentum i j) t)
    (hSymm : ∀ x, (X x).metric.IsSymm) (x : Space3) :
    HasDerivAt (fun s => gaugeData c g (s,x))
      ((X x).momentum.trace, WithLp.toLp 2 fun i =>
        ∑ j, partialD (fun y => traceFree (X y).metric i j) j x) t := by
  let F (i j : Axis) (q : ScalarModel.Four) :=
    g q i.succ j.succ - kr i j * (spatialBlock (g q)).trace / 3
  have hF (y : Space3) (i j : Axis) : ContDiffAt ℝ 2 (F i j) (t,y) :=
    (hg y i j).sub ((contDiffAt_const.mul (ContDiffAt.sum fun k _ => hg y k k)).div_const 3)
  have hTime (i j : Axis) (y : Space3) :
      d4 (F j i) 0 (t,y) = traceFree (X y).metric i j := by
    have hP (k l : Axis) := ((hg y k l).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hTrace : HasFDerivAt (fun q : ScalarModel.Four => (spatialBlock (g q)).trace)
        (∑ k : Axis, fderiv ℝ (fun q => g q k.succ k.succ) (t,y)) (t,y) :=
      HasFDerivAt.fun_sum fun k _ => (hP k k).hasFDerivAt
    have hDer := (hP j i).hasFDerivAt.sub (hTrace.const_mul (kr j i / 3))
    have hFn : (fun q : ScalarModel.Four =>
        g q j.succ i.succ - (kr j i / 3) * (spatialBlock (g q)).trace) = F j i := by
      funext q
      dsimp [F]
      ring
    change HasFDerivAt (fun q => g q j.succ i.succ - (kr j i / 3) * (spatialBlock (g q)).trace)
      _ (t,y) at hDer
    rw [hFn] at hDer
    rw [d4, hDer.fderiv]
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
    change d4 (fun q => g q j.succ i.succ) 0 (t,y) -
      (kr j i / 3) * (∑ k : Axis, d4 (fun q => g q k.succ k.succ) 0 (t,y)) = _
    simp only [hMetricRate, traceFree, Matrix.of_apply, (hSymm y).apply i j,
      show kr j i = kr i j by simp [kr, eq_comm]]
    ring
  have hRate (i j : Axis) :
      HasDerivAt (fun s => d4 (F j i) j.succ (s,x))
        (partialD (fun y => traceFree (X y).metric i j) j x) t := by
    have hs := (ADM.d4_smooth_at (hF x j i) j.succ).differentiableAt one_ne_zero
    have hEmbed : DifferentiableAt ℝ (fun s : ℝ => (s,x)) t :=
      differentiableAt_id.prodMk (differentiableAt_const (c := x))
    have hDiff : DifferentiableAt ℝ (fun s => d4 (F j i) j.succ (s,x)) t :=
      DifferentiableAt.comp t (g := d4 (F j i) j.succ) hs hEmbed
    have he : deriv (fun s => d4 (F j i) j.succ (s,x)) t =
        partialD (fun y => traceFree (X y).metric i j) j x := by
      rw [← ADM.d4_time hs, ADM.d4_comm_at (hF x j i),
        ADM.d4_space ((ADM.d4_smooth_at (hF x j i) 0).differentiableAt one_ne_zero),
        funext (hTime i j)]
    exact hDiff.hasDerivAt.congr_deriv he
  have hDivergence : HasDerivAt (fun s => fun i => ∑ j, d4 (F j i) j.succ (s,x))
      (fun i => ∑ j, partialD (fun y => traceFree (X y).metric i j) j x) t :=
    hasDerivAt_pi.mpr fun i => HasDerivAt.fun_sum fun j _ => hRate i j
  have hTrace : HasDerivAt (fun s => (densitized c g (s,x)).trace) ((X x).momentum.trace) t :=
    HasDerivAt.fun_sum fun i _ => hMomentumRate x i i
  let lift := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap
  exact hTrace.prodMk (lift.hasFDerivAt.comp_hasDerivAt t hDivergence)

/-- If two regular developments realize the two slice generators, then
equality of Hamiltonian gauge rates gives the time-derivative equality
in the physical reopening predicate. -/
theorem gaugeData_deriv_eq_of_generatorGaugeRates {c : Constants} {g₀ g₁ : Metric4} {t : ℝ}
    {X₀ X₁ : Space3 → Direction} (hEq : OfferGeneratorGaugeRatesEqual X₀ X₁)
    (h₀ : ∀ x, HasDerivAt (fun s => gaugeData c g₀ (s,x))
      ((X₀ x).momentum.trace, WithLp.toLp 2 fun i =>
        ∑ j, partialD (fun y => traceFree (X₀ y).metric i j) j x) t)
    (h₁ : ∀ x, HasDerivAt (fun s => gaugeData c g₁ (s,x))
      ((X₁ x).momentum.trace, WithLp.toLp 2 fun i =>
        ∑ j, partialD (fun y => traceFree (X₁ y).metric i j) j x) t) :
    ∀ x, deriv (fun s => gaugeData c g₁ (s,x)) t = deriv (fun s => gaugeData c g₀ (s,x)) t := by
  intro x
  rw [(h₁ x).deriv, (h₀ x).deriv, hEq.1 x, funext fun i => hEq.2 i x]

/-- The spatial flat trace and divergence calculate the actual gauge data
on a differentiable spacetime slice. -/
theorem gaugeData_eq_sliceReadout (c : Constants) {g : Metric4} {t : ℝ}
    (hg : ∀ (x : Space3) (i j : Axis), DifferentiableAt ℝ (fun p => g p i.succ j.succ) (t,x))
    (x : Space3) :
    gaugeData c g (t,x) =
      ((densitized c g (t,x)).trace, WithLp.toLp 2 fun i =>
        ∑ j, partialD (fun y => traceFree (spatialBlock (g (t,y))) j i) j x) := by
  refine Prod.ext rfl ?_
  apply congrArg (WithLp.toLp 2)
  funext i
  apply Finset.sum_congr rfl
  intro j _
  have hTrace : DifferentiableAt ℝ (fun p => (spatialBlock (g p)).trace) (t,x) :=
    (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hg x k k).hasFDerivAt).differentiableAt
  have he : (fun p : ScalarModel.Four => kr j i * (spatialBlock (g p)).trace / 3) =
      (fun p => (kr j i / 3) * (spatialBlock (g p)).trace) := by
    funext p
    ring
  have hDiv : DifferentiableAt ℝ (fun p => kr j i * (spatialBlock (g p)).trace / 3) (t,x) :=
    he.symm ▸ hTrace.const_mul (kr j i / 3)
  exact ADM.d4_space ((hg x j i).sub hDiv) j

end QG.Scalar.Geometry.AuxiliaryPrice
