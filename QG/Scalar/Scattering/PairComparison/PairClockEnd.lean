import QG.Scalar.Scattering.PairComparison.PairClockFlow
import QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

/-! Low-energy support and the signed free limits of the pair lower clock. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical LogMass RadialGroup QG.Spectral
open Canonical.LowerClock (low gate totalAction)

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
variable {ϑ : Cutoff} {w : ℕ → Option ℝ}

open private lowerClock_gate_in_low lowerClock_flow_difference_in_low
  from QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
open private lowerClock_groups_tendsto lowerClock_freeUnitary lowerClock_freeUnitary_symm
  lowerClock_halfPhase lowerClock_halfPhaseOp lowerClock_halfPhase_apply
  lowerClock_halfPhaseOp_apply lowerClock_halfPhaseOp_group lowerClock_halfPhaseOp_low
  lowerClock_halfPhase_continuous lowerClock_halfPhase_graph lowerClock_halfPhase_graphCore
  from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)

/-- At every signed flow time the pair insertion changes only the lower
lab-energy interval. -/
theorem pairClockFlow_low (g : GeneratorLaw p A false) (T : Carrier x ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (V : Op x.H) (hV : V.adjoint = -V)
    (hgate : gate x B * V * gate x B = V) (s : ℝ) (v : x.H.E) :
    low x B ((pairClockFlow p A hA T hT B V hV).run s v - v) =
      (pairClockFlow p A hA T hT B V hV).run s v - v := by
  apply lowerClock_flow_difference_in_low
  intro u hu y hy
  let U : collisionCoreSubmodule x := ⟨u, hu⟩
  have he := hy.unique (pairClockFlow_derivative p A hA g T hT B V hV U)
  have hg : gate x B (V (gate x B u)) = V u := DFunLike.congr_fun hgate u
  have hVu : low x B (V u) = V u := by rw [← hg, lowerClock_gate_in_low]
  rw [he, map_add, lowerClock_totalAction_low, hVu]

/-- A gate-supported correction with strong free limit zero on the core
leaves the signed half-collision limit in every canonical energy graph. -/
theorem pairClockFlow_translates (g : GeneratorLaw p A false) (T : Carrier x ϑ w)
    (hT : star T.op = -T.op) {B δ C : ℝ} (hB : B ∈ Ioc 0 δ)
    (hsmall : LowerClockSmallGraph x δ C) (V : Op x.H) (hV : V.adjoint = -V)
    (hgate : gate x B * V * gate x B = V) (out : Bool)
    (hcorrection : ∀ u : collisionCoreSubmodule x,
      Tendsto (fun t => delayFreeConjugate x V t u) (times out) (𝓝 0)) (s : ℝ) :
    translates x ((pairClockFlow p A hA T hT B V hV).run s) out
      (1 - low x B + collision x ((if out then -1/2 else 1/2) * s) * low x B) := by
  let q : ℝ := if out then -1/2 else 1/2
  let P := low x B
  let F := pairClockFlow p A hA T hT B V hV
  let W := lowerClock_halfPhaseOp x B (q*s)
  change translates x (F.run s) out W
  let U (t r : ℝ) := Recognition.conjugate (lowerClock_freeUnitary x t).symm (F.run r)
  have hU (t r : ℝ) (v : x.H.E) : U t r v = x.F.free (-t) (F.run r (x.F.free t v)) := by
    change (lowerClock_freeUnitary x t).symm (F.run r ((lowerClock_freeUnitary x t) v)) = _
    rw [lowerClock_freeUnitary_symm]
    rfl
  choose S hS using fun t => Boson.stone_exists (U t)
    (fun r k v => by rw [hU, hU, delay_free_cancel, ← F.group, hU])
    (fun v => by simp only [hU]; exact (x.F.free (-t)).continuous.comp (F.continuous _))
  obtain ⟨R, hR⟩ := Boson.stone_exists (fun r => lowerClock_halfPhase g B (q*r))
    (fun r k v => by
      simp only [lowerClock_halfPhase_apply, lowerClock_halfPhaseOp_group g, mul_add])
    (fun v => (lowerClock_halfPhase_continuous g B v).comp (continuous_const.mul continuous_id))
  have hq : q ≠ 0 := by cases out <;> norm_num [q]
  have hStrong (v : x.H.E) :
      Tendsto (fun t => x.F.free (-t) (F.run s (x.F.free t v))) (times out) (𝓝 (W v)) := by
    have hr := lowerClock_groups_tendsto U _ S R hS hR (lowerClock_halfPhase_graphCore g B q hq hR)
      (l := times out) (by
      intro u hu y hy
      let u' : collisionCoreSubmodule x := ⟨u, hu⟩
      obtain ⟨z, hz, rfl⟩ := (lowerClock_halfPhase_graph g B q hq hR).mp hy
      have hz' := graphUnique (LowerClock.low_graph g B (lowerClock_coreK_graph g u')) hz
      let a (t : ℝ) := x.F.free (-t) (totalAction g T B (lowerClock_freeCore t u'))
      let b (t : ℝ) := delayFreeConjugate x V t u'
      have hphase : (if out then -Complex.I/2 else Complex.I/2) • z = Complex.I • (q • z) := by
        rw [← Complex.coe_smul, smul_smul]
        congr 1
        cases out <;> norm_num [q, div_eq_mul_inv, mul_comm]
      have ha : Tendsto a (times out) (𝓝 (Complex.I • (q • z))) := by
        have hl := lowerClock_totalAction_free_tendsto g T hB hsmall out u'
        rwa [hz', hphase] at hl
      refine ⟨fun t => -Complex.I • (a t + b t), ?_, ?_⟩
      · intro t
        have hd := pairClockFlow_derivative p A hA g T hT B V hV (lowerClock_freeCore t u')
        have he := ((x.F.free (-t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
        simp only [hU, a, b, delayFreeConjugate_apply, smul_smul, mul_neg, Complex.I_mul_I,
          neg_neg, one_smul, map_add] at he ⊢
        exact he
      · simpa only [add_zero, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using
          ((ha.add (hcorrection u')).const_smul (-Complex.I))) s v
    simpa only [hU, lowerClock_halfPhase_apply, W] using hr
  refine ⟨hStrong, ?_⟩
  intro a _ v ε hε
  let f (t : ℝ) := x.F.free (-t) (F.run s (x.F.free t v)) - W v
  have hl : Tendsto f (times out) (𝓝 0) := by
    simpa only [f, sub_self] using (hStrong v).sub_const (W v)
  have hs (t : ℝ) : P (f t) = f t := by
    have hcomm (r : ℝ) (z : x.H.E) : P (x.F.free r z) = x.F.free r (P z) :=
      delayFreeCommutation_of_energyProjection x measurableSet_Ioo r z
    have hlimit : P (W v - v) = W v - v := by
      have hW : P (W v) = collisionUnitary x (q*s) (P v) :=
        lowerClock_halfPhaseOp_low g B (q*s) (v : x.H.E)
      rw [map_sub, hW, lowerClock_halfPhaseOp_apply]
      abel
    have hprop := pairClockFlow_low p A hA g T hT B V hV hgate s (x.F.free t v)
    have hprop' : P (x.F.free (-t) (F.run s (x.F.free t v)) - v) =
        x.F.free (-t) (F.run s (x.F.free t v)) - v := by
      have he := congrArg (x.F.free (-t)) hprop
      change x.F.free (-t) (P (F.run s (x.F.free t v) - x.F.free t v)) = _ at he
      have hcancel : x.F.free (-t) (x.F.free t (v : x.H.E)) = v := by
        simpa only [neg_neg] using delay_free_cancel x (-t) (v : x.H.E)
      rw [← hcomm, map_sub, hcancel] at he
      exact he
    have hf : f t = (x.F.free (-t) (F.run s (x.F.free t v)) - v) - (W v - v) := by
      dsimp only [f]; abel
    rw [hf, map_sub, hprop', hlimit]
  obtain ⟨z, hz, hlim⟩ := delay_graph_tendsto x.F.energy (S := Ioo 0 B)
    measurableSet_Ioo hB.1.le (fun _ he => ⟨he.1.le, he.2.le⟩) hl hs
  filter_upwards [hlim.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hε))] with t ht
  exact ⟨z t, hz t, ht.le⟩

end QG.Scalar.Scattering
