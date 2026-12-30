import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.ContinuousMap.Compact

/-! Closure of smoothly varying cell profiles with analytic parameter dependence
of every spatial derivative in the supremum norm. -/

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The closed interval for the scaled cell profile. -/
abbrev StationCellInterval := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Profiles are smooth at each spatial point of the cell and each spatial
derivative on the cell has an analytic continuous-map representative. -/
def StationCellRegular (U : Set P) (f : P → ℝ → ℝ) : Prop :=
  (∀ p ∈ U, ∀ x ∈ StationCellInterval, ContDiffAt ℝ ∞ (f p) x) ∧
    ∀ k : ℕ, ∃ F : P → C(StationCellInterval, ℝ), AnalyticOnNhd ℝ F U ∧
      ∀ p ∈ U, ∀ x, F p x = iteratedDeriv k (f p) x

namespace StationCellRegular

variable {U : Set P} {f g : P → ℝ → ℝ}

/-- A fixed smooth spatial profile gives a regular family. -/
theorem fixed {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    StationCellRegular U (fun _ => u) := by
  refine ⟨fun _ _ _ _ => hu.contDiffAt, fun k => ?_⟩
  let F : C(StationCellInterval, ℝ) :=
    ⟨fun x => iteratedDeriv k u x,
      (hu.continuous_iteratedDeriv k (by simp)).comp continuous_subtype_val⟩
  exact ⟨fun _ => F, fun _ _ => analyticAt_const, fun _ _ _ => rfl⟩

/-- An analytic function of the parameter gives a regular spatially constant profile. -/
theorem parameter {v : P → ℝ} (hv : AnalyticOnNhd ℝ v U) :
    StationCellRegular U (fun p _ => v p) := by
  refine ⟨fun _ _ _ _ => contDiffAt_const, fun k => ?_⟩
  cases k with
  | zero =>
    let L : ℝ →L[ℝ] C(StationCellInterval, ℝ) := ContinuousLinearMap.const ℝ _
    exact ⟨fun p => L (v p), fun p hp => (L.analyticAt (v p)).comp (hv p hp),
      fun _ _ _ => rfl⟩
  | succ k =>
    refine ⟨fun _ => 0, fun _ _ => analyticAt_const, fun p _ x => ?_⟩
    simp [iteratedDeriv_const]

/-- Spatial differentiation shifts the index of the analytic representatives. -/
theorem deriv (hf : StationCellRegular U f) :
    StationCellRegular U (fun p => deriv (f p)) := by
  refine ⟨fun p hp x hx => (hf.1 p hp x hx).derivWithin (by simp), fun k => ?_⟩
  obtain ⟨F, hF, hEval⟩ := hf.2 (k + 1)
  exact ⟨F, hF, fun p hp x => by simpa only [iteratedDeriv_succ'] using hEval p hp x⟩

/-- Pointwise sums of two regular profiles are regular. -/
theorem add (hf : StationCellRegular U f) (hg : StationCellRegular U g) :
    StationCellRegular U (fun p x => f p x + g p x) := by
  refine ⟨fun p hp x hx => (hf.1 p hp x hx).add (hg.1 p hp x hx), fun k => ?_⟩
  obtain ⟨F, hF, hEvalF⟩ := hf.2 k
  obtain ⟨G, hG, hEvalG⟩ := hg.2 k
  refine ⟨fun p => F p + G p, fun p hp => (hF p hp).add (hG p hp), fun p hp x => ?_⟩
  rw [ContinuousMap.add_apply, hEvalF p hp x, hEvalG p hp x, iteratedDeriv_fun_add
    ((hf.1 p hp x x.property).of_le (by simp)) ((hg.1 p hp x x.property).of_le (by simp))]

/-- The finite Leibniz sum gives the analytic representatives of a product. -/
theorem mul (hf : StationCellRegular U f) (hg : StationCellRegular U g) :
    StationCellRegular U (fun p x => f p x * g p x) := by
  refine ⟨fun p hp x hx => (hf.1 p hp x hx).mul (hg.1 p hp x hx), fun k => ?_⟩
  choose F hF hEvalF using hf.2
  choose G hG hEvalG using hg.2
  let L (i : ℕ) : C(StationCellInterval, ℝ) :=
    ContinuousMap.const _ (k.choose i : ℝ)
  refine ⟨fun p => ∑ i ∈ Finset.range (k + 1), L i * F i p * G (k - i) p, ?_, ?_⟩
  · intro p hp
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_const.mul (hF i p hp)).mul (hG (k - i) p hp)
  · intro p hp x
    rw [iteratedDeriv_fun_mul ((hf.1 p hp x x.property).of_le (by simp))
      ((hg.1 p hp x x.property).of_le (by simp))]
    simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, L, ContinuousMap.const_apply,
      hEvalF _ p hp x, hEvalG _ p hp x]

/-- Finite pointwise sums preserve regularity. -/
theorem sum {ι : Type} (s : Finset ι) {a : ι → P → ℝ → ℝ}
    (h : ∀ i ∈ s, StationCellRegular U (a i)) :
    StationCellRegular U (fun p x => ∑ i ∈ s, a i p x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (fixed (U := U) (u := fun _ => 0) contDiff_const)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end StationCellRegular


end QG.Scalar.Measurements.Stations
