import QG.Scalar.Scattering.Shifts.HardShiftGatedEnds
import QG.Scalar.Scattering.PairComparison.PairCountClip
import QG.Scalar.Scattering.LowerClock.LowerClipGraph

/-! Bounds and signed free limits for the bounded pair lower shift. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical RadialGroup QG.Spectral BoundedInteraction.Group
open Canonical.LowerClock (gate low)

set_option autoImplicit false

open private skewExponentialFlow skew_to_selfAdjoint skew_mul_I skewExponential_deriv_zero
  closure_core_graph_bounded from QG.Scalar.Scattering.Shifts.HardShiftGatedFlow
open private lowerClock_gate_in_low lowerClock_flow_difference_in_low
  from QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
open private delayExp_free_tendsto from QG.Scalar.Scattering.Delay.DelayPulseAssembly
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {x : Realized c}

/-- The canonical flow of the bounded skew pair shift. -/
def pairShiftFlow (X : Op x.H) (hX : X.adjoint = -X) : RadialGroup.Flow x :=
  skewExponentialFlow X hX

theorem pairShiftFlow_apply (X : Op x.H) (hX : X.adjoint = -X) (s : ℝ) (v : x.H.E) :
    (pairShiftFlow X hX).run s v = exp (s • X) v := by
  change (exponentialGroup ((-Complex.I) • X) (skew_to_selfAdjoint X hX)).U s v = _
  rw [exponentialGroup_apply, skew_mul_I]

/-- A bounded gated shift with one-step occupation growth and zero strong
free limits gives both graph controls and trivial translates at each time. -/
theorem pairShiftFlow_bounds (X : Op x.H) (hX : X.adjoint = -X) {B : ℝ} (hB : 0 < B)
    (hgate : gate x B * X = X)
    (hstep : ∀ n u, finiteCount x n u → finiteCount x (n+1) (X u))
    (hlim : ∀ u : x.H.E, Tendsto (fun t => delayFreeConjugate x X t u) (cocompact ℝ) (𝓝 0))
    (s : ℝ) :
    let U := (pairShiftFlow X hX).run s
    (∀ v, low x B (U v - v) = U v - v) ∧
      GraphControl x.F.energy U ∧ DS.jointPowers x.F U ∧ ∀ out, translates x U out 1 := by
  let F := pairShiftFlow X hX
  let U := F.run s
  have hDeriv (v : x.H.E) : HasDerivAt (fun t => F.run t v) (X v) 0 := by
    simpa only [F, pairShiftFlow_apply] using skewExponential_deriv_zero X v
  have hSupport : ∀ v, low x B (U v - v) = U v - v := by
    apply lowerClock_flow_difference_in_low F B _ s
    intro v _ y hy
    have hg : gate x B (X v) = X v := DFunLike.congr_fun hgate v
    rw [hy.unique (hDeriv v), ← hg, lowerClock_gate_in_low, hg]
  have hClip (r : ℕ) : ∃ K ≥ (0 : ℝ), ∀ L v,
      ‖radialClip (radialNumber x) 0 L r (U v)‖ ≤ K * ‖radialClip (radialNumber x) 0 L r v‖ := by
    let J : Op x.H := (-Complex.I) • X
    let G := exponentialGroup J (skew_to_selfAdjoint X hX)
    obtain ⟨S, hS⟩ := Boson.stone_exists G.U G.add G.continuous
    have hGraph (v y : x.H.E) : Graph S.operator v y ↔ y = J v := by
      rw [← hS.2]
      constructor
      · intro hy
        have he := congrArg (fun z : x.H.E => (-Complex.I) • z) (hy.unique (hDeriv v))
        simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, J, smul_apply] using he
      · rintro rfl
        simp only [J, smul_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        exact hDeriv v
    have hc : IsGraphCore S.operator (collisionCore x) := by
      intro v y
      simp only [hGraph, closure_core_graph_bounded, Set.mem_ofPred_eq]
    have hdom : collisionCore x ⊆ S.operator.domain := fun v _ => ((hGraph v (J v)).mpr rfl).choose
    apply pairCountClip G hS hc hdom (norm_nonneg X) _ s r
    intro n v hv y hy
    rw [hy.unique (hDeriv v)]
    refine ⟨hstep n v hv, ?_⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    calc
      ‖X v‖ ≤ (‖X‖ * 1) * ‖(v : x.H.E)‖ := by simpa only [mul_one] using X.le_opNorm (v : x.H.E)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (norm_nonneg X)) (norm_nonneg _)
  obtain ⟨hEnergy, hJoint⟩ := lower_graphs_of_clip hB.le U hSupport hClip
  refine ⟨hSupport, hEnergy, hJoint, fun out => ?_⟩
  have hScaled (v : x.H.E) : Tendsto (fun t => delayFreeConjugate x (s • X) t v)
      (cocompact ℝ) (𝓝 ((0 : Op x.H) v)) := by
    simp only [delayFreeConjugate, mul_smul_comm, smul_mul_assoc, smul_apply, zero_apply]
    simpa only [smul_zero, delayFreeConjugate] using (hlim v).const_smul s
  have hEnd (v : x.H.E) :
      Tendsto (fun t => x.F.free (-t) (U (x.F.free t v))) (times out) (𝓝 v) := by
    simp only [U, F, pairShiftFlow_apply]
    simpa only [delayFreeConjugate_apply, exp_zero, one_apply_eq_self] using
      (delayExp_free_tendsto (s • X) 0 hScaled v).mono_left (times_le_cocompact out)
  refine ⟨fun v => by simpa only [one_apply_eq_self] using hEnd v, ?_⟩
  intro q _ v ε hε
  let D (t : ℝ) := x.F.free (-t) (U (x.F.free t v.val)) - v.val
  have hD (t : ℝ) : low x B (D t) = D t := by
    have hcomm (z : x.H.E) : low x B (x.F.free (-t) z) = x.F.free (-t) (low x B z) :=
      delayFreeCommutation_of_energyProjection x measurableSet_Ioo (-t) z
    have hcancel : x.F.free (-t) (x.F.free t v.val) = v.val := by
      simpa only [neg_neg] using delay_free_cancel x (-t) v.val
    have he := congrArg (x.F.free (-t)) (hSupport (x.F.free t v.val))
    rw [← hcomm, map_sub, hcancel] at he
    exact he
  have hZero : Tendsto D (times out) (𝓝 0) := by
    simpa only [D, sub_self] using (hEnd v.val).sub_const v.val
  obtain ⟨z, hz, ht⟩ := delay_graph_tendsto x.F.energy (S := Ioo 0 B)
    measurableSet_Ioo hB.le (fun _ he => ⟨he.1.le, he.2.le⟩) hZero hD
  filter_upwards [ht.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hε))] with t he
  simpa only [one_apply_eq_self] using
    (show x.F.energy.graphBound q (D t) ε from ⟨z t, hz t, he.le⟩)

end QG.Scalar.Scattering
