import QG.Scalar.Scattering.Shifts.HardShiftGatedForward
import QG.Scalar.Scattering.LowerClock.LowerClockEnergySupport

/-! Energy graph end tests for the gated hard-shift flow. -/

noncomputable section
open Filter NormedSpace ContinuousLinearMap Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialGroup LowerClock

open private delayExp_free_tendsto from QG.Scalar.Scattering.Delay.DelayPulseAssembly
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private lowerClock_gate_in_low from QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
open private power_graph_of_projection bandSymbol_bound from QG.Scalar.Scattering.Delay.DelayGraphLimits

variable {c : Constants} {x : Realized c} {B : ℝ}

theorem hardShiftGatedFlow_displacement_low (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (s : ℝ) (u : x.H.E) :
    let d := (hardShiftGatedFlow hB hsmall).run s u - u
    low x B d = d := by
  intro d
  have hd : gate x B d = d := hardShiftGatedFlow_displacement_gate hB hsmall s u
  rw [← hd, lowerClock_gate_in_low, hd]

theorem hardShiftGatedFlow_translates (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (hAdj : ∀ u : x.H.E, Tendsto (fun t : ℝ =>
      delayFreeConjugate x (hardShiftGatedRaising hB hsmall).adjoint t u) (cocompact ℝ) (𝓝 0))
    (out : Bool) (s : ℝ) :
    translates x (hardShiftGatedFlow hB hsmall |>.run s) out 1 := by
  let F := hardShiftGatedFlow (x := x) hB hsmall
  let J := hardShiftGatedSkew (x := x) hB hsmall
  have hJ (u : x.H.E) : Tendsto (fun t : ℝ => delayFreeConjugate x J t u)
      (cocompact ℝ) (𝓝 0) := by
    have ha := (hardShiftGatedRaising_freeConjugate_tendsto hB hsmall u).sub (hAdj u)
    rw [sub_self] at ha
    simpa only [J, hardShiftGatedSkew, delayFreeConjugate, mul_sub, sub_mul, sub_apply,
      mul_apply_eq_comp] using ha
  have hXs (u : x.H.E) : Tendsto (fun t : ℝ => delayFreeConjugate x (s • J) t u)
      (cocompact ℝ) (𝓝 ((0 : Op x.H) u)) := by
    simp only [delayFreeConjugate, mul_smul_comm, smul_mul_assoc, smul_apply, zero_apply]
    simpa only [smul_zero, delayFreeConjugate] using (hJ u).const_smul s
  have hEnd (u : x.H.E) :
      Tendsto (fun t => x.F.free (-t) (F.run s (x.F.free t u))) (times out) (𝓝 u) := by
    simp only [F, hardShiftGatedFlow_apply]
    simpa only [delayFreeConjugate_apply, exp_zero, one_apply_eq_self] using
      (delayExp_free_tendsto (s • J) 0 hXs u).mono_left (times_le_cocompact out)
  refine ⟨fun u => by simpa only [one_apply_eq_self] using hEnd u, ?_⟩
  intro q hq u ε hε
  let D (t : ℝ) := x.F.free (-t) (F.run s (x.F.free t u.val)) - u.val
  have hD (t : ℝ) : low x B (D t) = D t := by
    let w := F.run s (x.F.free t u.val) - x.F.free t u.val
    have he : D t = x.F.free (-t) w := by
      have hcancel : x.F.free (-t) (x.F.free t u.val) = u.val := by
        simpa only [neg_neg] using delay_free_cancel x (-t) u.val
      simp only [D, w, map_sub, hcancel]
    have hw : gate x B w = w := hardShiftGatedFlow_displacement_gate hB hsmall s _
    have hd : gate x B (D t) = D t := by rw [he, gate_free_commute, hw]
    rw [← hd, lowerClock_gate_in_low, hd]
  let C := (1+B)^(max q 0)
  have hC : 0 ≤ C := Real.rpow_nonneg (by linarith) _
  obtain ⟨Hq, hHq, hgraph⟩ := power_graph_of_projection x.F.energy
    (S := Ioo 0 B) measurableSet_Ioo (p := q) hC
    (fun e he => bandSymbol_bound (show e ∈ Icc 0 B from ⟨he.1.le, he.2.le⟩))
  have hV : Tendsto D (times out) (𝓝 0) := by
    simpa only [D, sub_self] using (hEnd u.val).sub_const u.val
  have hlim := (Hq.continuous.tendsto 0).comp hV
  have hsmall' : ∀ᶠ t in times out, ‖Hq (D t)‖ < ε := by
    have ht := hlim.norm
    simp only [map_zero, norm_zero, Function.comp_apply] at ht
    exact ht.eventually_lt_const hε
  filter_upwards [hsmall'] with t ht
  have hh := hgraph (D t)
  change Graph (x.F.energy.power q) (low x B (D t)) (Hq (D t)) at hh
  rw [hD] at hh
  simpa only [one_apply_eq_self] using
    (show x.F.energy.graphBound q (D t) ε from ⟨Hq (D t),hh,ht.le⟩)

theorem hardShiftGatedFlow_trivialEnds (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (hAdj : ∀ u : x.H.E, Tendsto (fun t : ℝ =>
      delayFreeConjugate x (hardShiftGatedRaising hB hsmall).adjoint t u) (cocompact ℝ) (𝓝 0)) :
    trivialEnds x ((hardShiftGatedFlow hB hsmall).run 1) := by
  let F := hardShiftGatedFlow (x := x) hB hsmall
  have he : (F.run 1).symm = F.run (-1) := by
    ext v
    apply (F.run 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← F.group,
      show (1 : ℝ)+(-1) = 0 by norm_num, F.zero]
  intro out
  exact ⟨hardShiftGatedFlow_translates hB hsmall hAdj out 1,
    he ▸ hardShiftGatedFlow_translates hB hsmall hAdj out (-1)⟩

end QG.Scalar.Scattering
