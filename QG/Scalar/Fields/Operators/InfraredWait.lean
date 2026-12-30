import QG.Scalar.Fields.Operators.InfraredBridge
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import Mathlib.Analysis.Analytic.Within
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integration of the actual Hamiltonian speed in ordinary amplitude coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow Boson
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem amplitude_of_X_zero {y : Amp} (hy : X 0 y) : Amplitude y := by
  have he : xWeight 0 y = y := by funext k; simp [xWeight, weightedAmp]
  simpa only [X, he] using hy

/-- Analyticity on the physical gradient image suffices for smooth
composition with a parameter family staying in the canonical ball. -/
theorem canonical_gradient_contDiffOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {U : Set P} (hU : IsOpen U) {y : P → Amp} (hy : ∀ p ∈ U, inBall e.radius (y p))
    {n : ℕ∞ω} (hc : ContDiffOn ℝ n (fun p => coordinates 2 (y p)) U) :
    ContDiffOn ℝ n (fun p => coordinates 2 (e.grad (y p))) U := by
  obtain ⟨H, hH, hHe⟩ := e.strongAnalytic.gradient
  intro p hp
  obtain ⟨G, _, he, ha⟩ := (hH (coordinates 2 (y p)) ⟨y p, hy p hp, rfl⟩).exists_analyticAt
  apply ContDiffAt.contDiffWithinAt
  apply (ha.contDiffAt.comp p ((hc p hp).contDiffAt (hU.mem_nhds hp))).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hp] with q hq
  have hq' : coordinates 2 (y q) ∈ insert (coordinates 2 (y p))
      (coordinates 2 '' {v | inBall e.radius v}) := mem_insert_of_mem _ ⟨y q, hy q hq, rfl⟩
  exact (hHe (y q) (hy q hq)).2.symm.trans (he hq')

/-- An actual signed wait produces an ordinary-amplitude increment equal
to the Bochner integral of the infrared-regular Hamiltonian speed. -/
theorem ordinary_increment_of_solved_wait {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {y : Amp} {f : ℝ → Amp} {T a b : ℝ}
    (hf : solves e.radius e.grad y f T) (ha : a ∈ Icc (-T) T) (hb : b ∈ Icc (-T) T) :
    Amplitude (toAmp c (f b - f a)) ∧
      coordinates 0 (toAmp c (f b - f a)) =
        ∫ t in a..b, infraredGenerator c (coordinates 2 (e.grad (f t))) := by
  let I := [[a, b]]
  have hsub : I ⊆ Icc (-T) T := uIcc_subset_Icc ha hb
  have hgrad (t : ℝ) (ht : t ∈ I) := (e.analytic _ (hf.2 t (hsub ht)).1).1
  have htime (t : ℝ) (ht : t ∈ I) (m : ℕ) :=
    solves_coordinates_hasDerivAt hf m t (hsub ht)
  have hcont : ContinuousOn (fun t => coordinates 2 (e.grad (f t))) I := by
    obtain ⟨H, hH, hHe⟩ := e.strongAnalytic.gradient
    have hc : ContinuousOn (fun t => coordinates 2 (f t)) I :=
      fun t ht => (htime t ht 2).continuousAt.continuousWithinAt
    exact (hH.continuousOn.comp hc (fun t ht => ⟨f t, (hf.2 t (hsub ht)).1, rfl⟩)).congr
      (fun t ht => (hHe _ (hf.2 t (hsub ht)).1).2.symm)
  let H (t : ℝ) := infraredGenerator c (coordinates 2 (e.grad (f t)))
  have hHcont : ContinuousOn H I := (infraredGenerator c).continuous.comp_continuousOn hcont
  let p := ∫ t in a..b, H t
  let F (t : ℝ) := regularEnergyBridge c (coordinates 0 (f t))
  have hderiv (t : ℝ) (ht : t ∈ I) :
      HasDerivAt F (ordinaryEnergyBridge c (H t)) t := by
    have h := (regularEnergyBridge c).hasFDerivAt.comp_hasDerivAt t (htime t ht 0)
    have hs := infraredGenerator_apply (c := c) (hgrad t ht)
    have hx := amplitude_of_X_zero (vectorField_X0 (hgrad t ht))
    have he := ordinaryEnergyBridge_eq hx hs.1
    rw [hs.2] at he
    exact he.symm ▸ h
  have hp : ordinaryEnergyBridge c p = F b - F a := by
    have hc : ContinuousOn (fun t => ordinaryEnergyBridge c (H t)) I :=
      (ordinaryEnergyBridge c).continuous.comp_continuousOn hHcont
    have hEq : EqOn (deriv F) (fun t => ordinaryEnergyBridge c (H t)) I :=
      fun t ht => (hderiv t ht).deriv
    have hi : IntervalIntegrable (deriv F) volume a b := (hc.congr hEq).intervalIntegrable
    change ordinaryEnergyBridge c (∫ t in a..b, H t) = F b - F a
    rw [← (ordinaryEnergyBridge c).intervalIntegral_comp_comm hHcont.intervalIntegrable,
      ← intervalIntegral.integral_deriv_eq_sub (fun t ht => (hderiv t ht).differentiableAt) hi]
    apply intervalIntegral.integral_congr
    intro t ht
    exact (hderiv t ht).deriv.symm
  have hXₐ := (hf.2 a ha).2.1 0
  have hXᵦ := (hf.2 b hb).2.1 0
  apply ordinaryEnergyBridge_realize (amplitude_of_X_zero (x_sub hXᵦ hXₐ))
  rw [hp, coordinates_sub hXᵦ hXₐ, map_sub]

end QG.Scalar.Fields
