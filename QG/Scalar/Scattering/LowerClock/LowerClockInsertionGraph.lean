import QG.Scalar.Scattering.LowerClock.LowerClockSpliceFlow
import QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

/-! Energy interval support and energy graph preservation of the lower insertion. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition LogMass RadialGroup
open Canonical.LowerClock (gate low gate_wave energySlice totalAction)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {w : ℕ → Option ℝ}

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private power_graph_of_projection bandSymbol_bound from QG.Scalar.Scattering.Delay.DelayGraphLimits

private theorem lowerClock_gate_in_low (B : ℝ) (u : x.H.E) : low x B (gate x B u) = gate x B u := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [energy_wave x (measurableSet_Ioo (a := (0 : ℝ)) (b := B)) n (gate x B u),
    gate_wave (x := x) (B := B) n u] with k he hg
  change x.F.wave n (low x B (gate x B u)) k = _ at he
  rw [he, hg]
  by_cases h : 2 ≤ n ∧ (freeTotal c.hbar k).1 ∈ energySlice c B n
  · exact ite_eq_left ⟨h.2.1, h.2.2.1⟩
  · simp only [h, ite_false, ite_self]

private theorem lowerClock_flow_difference_in_low (F : Flow x) (B : ℝ)
    (hcore : ∀ u ∈ collisionCore x, ∀ y, HasDerivAt (fun t => F.run t u) y 0 → low x B y = y)
    (s : ℝ) (v : x.H.E) : low x B (F.run s v - v) = F.run s v - v := by
  let L := low x B - 1
  have hrange (u y : x.H.E) (h : HasDerivAt (fun t => F.run t u) y 0) : L y = 0 := by
    have hclosed : IsClosed {q : x.H.E × x.H.E | L q.2 = 0} :=
      isClosed_eq (L.continuous.comp continuous_snd) continuous_const
    apply closure_minimal _ hclosed ((F.closed u y).mp h)
    rintro ⟨u', y'⟩ ⟨hu', hy'⟩
    change low x B y' - y' = 0
    rw [hcore u' hu' y' hy', sub_self]
  have he : (fun z => L (F.run s z)) = fun z => L z := by
    apply Continuous.ext_on (dense_collisionCore x) (L.continuous.comp (F.run s).continuous) L.continuous
    intro u hu
    obtain ⟨y, hy⟩ := F.core u hu
    have hzero (r : ℝ) : HasDerivAt (fun t => L (F.run t u)) 0 r := by
      have h₀ := ((unitaryOp (F.run r)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
      have h₁ : HasDerivAt (fun t => F.run t (F.run r u)) (F.run r y) 0 := by
        have heq : (fun t => F.run r (F.run t u)) = fun t => F.run t (F.run r u) := by
          funext t
          rw [← F.group, add_comm r t, F.group]
        rw [← heq]
        exact h₀
      have h₂ : HasDerivAt (fun t => F.run t (F.run r u)) (F.run r y) (r-r) := by
        rw [sub_self]
        exact h₁
      have ht := h₂.comp_sub_const r r
      simp_rw [← F.group, sub_add_cancel] at ht
      have hl := ((L.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt r ht
      change HasDerivAt (fun t => L (F.run t u)) (L (F.run r y)) r at hl
      rw [hrange _ _ h₁] at hl
      exact hl
    simpa only [Function.comp_apply, F.zero] using is_const_of_deriv_eq_zero
      (fun r => (hzero r).differentiableAt) (fun r => (hzero r).deriv) s 0
  have hz : L (F.run s v - v) = 0 := by rw [map_sub, congrFun he v, sub_self]
  exact sub_eq_zero.mp (show low x B (F.run s v - v) - (F.run s v - v) = 0 from hz)

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

/-- At every signed time the lower insertion differs from the identity
only on the physical lab-energy interval of the lower comparison. -/
theorem lowerClockInsertion_difference_in_low (T : Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (V : Op h.fullSignedRealization.H) (hV : V.adjoint = -V)
    (hgate : gate h.fullSignedRealization B * V * gate h.fullSignedRealization B = V)
    (s : ℝ) (u : h.fullSignedRealization.H.E) :
    let v := (h.lowerClockInsertion T hT B V hV).run s u - u
    low h.fullSignedRealization B v = v := by
  apply lowerClock_flow_difference_in_low
  intro z hz y hy
  let z' : collisionCoreSubmodule h.fullSignedRealization := ⟨z, hz⟩
  have hy' := hy.unique (h.lowerClockSpliceGroup_derivative T hT B V hV z')
  have hg := DFunLike.congr_fun hgate z
  change gate h.fullSignedRealization B (V (gate h.fullSignedRealization B z)) = V z at hg
  have hVz : low h.fullSignedRealization B (V z) = V z := by
    rw [← hg, lowerClock_gate_in_low]
  rw [hy', map_add, lowerClock_totalAction_low, hVz]

/-- The physical insertion preserves every energy power graph in both
directions. The graph norm of the change has a bound uniform in time. -/
theorem lowerClockInsertion_energyGraph (T : Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) {B : ℝ} (hB : 0 ≤ B) (V : Op h.fullSignedRealization.H)
    (hV : V.adjoint = -V)
    (hgate : gate h.fullSignedRealization B * V * gate h.fullSignedRealization B = V)
    (a s : ℝ) {u y : h.fullSignedRealization.H.E}
    (hy : Graph (h.fullSignedRealization.F.energy.power a) u y) :
    ∃ z, Graph (h.fullSignedRealization.F.energy.power a)
      ((h.lowerClockInsertion T hT B V hV).run s u) z ∧
      ‖z-y‖ ≤ 2 * (1 + B)^(max a 0) * ‖u‖ := by
  let F := h.lowerClockInsertion T hT B V hV
  let D := F.run s u - u
  let C := (1+B)^(max a 0)
  have hC : 0 ≤ C := Real.rpow_nonneg (by linarith) _
  obtain ⟨J, hJ, hgraph⟩ := power_graph_of_projection h.fullSignedRealization.F.energy
    (S := Ioo 0 B) measurableSet_Ioo (p := a) hC
    (fun e he => bandSymbol_bound (show e ∈ Icc 0 B from ⟨he.1.le, he.2.le⟩))
  have hD := hgraph D
  change Graph _ (low h.fullSignedRealization B D) (J D) at hD
  rw [h.lowerClockInsertion_difference_in_low T hT B V hV hgate s u] at hD
  refine ⟨J D + y, ?_, ?_⟩
  · obtain ⟨hd, hd'⟩ := hD
    obtain ⟨hu, hu'⟩ := hy
    have ha := (h.fullSignedRealization.F.energy.power a).map_add ⟨D, hd⟩ ⟨u, hu⟩
    have hsum : D + u = F.run s u := sub_add_cancel _ _
    rw [← hsum]
    exact ⟨Submodule.add_mem _ hd hu, ha.trans (congrArg₂ (· + ·) hd' hu')⟩
  · rw [add_sub_cancel_right]
    calc
      _ ≤ ‖J‖ * ‖D‖ := J.le_opNorm _
      _ ≤ C * ‖D‖ := mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
      _ ≤ C * (‖F.run s u‖ + ‖u‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC
      _ = _ := by rw [(F.run s).norm_map]; ring

end FullCollisionCoreBounds
end QG.Scalar.Scattering
