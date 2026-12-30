import QG.Scalar.Measurements.Stations.Cells.StationCellCore

/-! Identify the local odd-wave input, with the conformal radius fixed
in the time differentiation. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations.StationCellCore

set_option autoImplicit false

variable {C : StationCellCore} {U : Set StationCellPoint} {p : StationCellPoint}

/-- The time derivative is that of the full odd potential. Here factor
is the conformal metric coefficient and mass is in length units. -/
theorem potential_eq (C : StationCellCore) (p : StationCellPoint) (a : ℝ) (i : ℕ) (x : ℝ) :
    C.potential p a i x =
      iteratedDeriv i (fun t =>
        let z := ((p.1.2,x),t)
        a * C.factor z / C.area z^2 - 6 * C.factor z * C.mass z / C.area z^3)
        (p.1.2.2.1 - x) := by
  unfold potential
  congr 1
  funext t
  simp only [part, Bool.false_eq_true, ↓reduceIte]
  ring

theorem Analytic.potential (h : C.Analytic U) (hp : p ∈ U) (a : ℝ) (i : ℕ)
    (ξ : ℝ) (hξ : ξ ∈ StationCellInterval) :
    C.potential p a i (C.coordinate p ξ) =
      (C.wave p).potential i false ξ + a * (C.wave p).potential i true ξ := by
  have hD (s : Bool) : ContDiffAt ℝ i (fun t => C.part s ((p.1.2,C.coordinate p ξ),t))
      (p.1.2.2.1 - C.coordinate p ξ) :=
    ((h _ hp _ hξ).part s |>.fun_comp
      (f := fun t => ((p.1.2,C.coordinate p ξ),t)) (analyticAt_const.prod analyticAt_id)).contDiffAt
  rw [StationCellCore.potential,iteratedDeriv_fun_add (hD false) (contDiffAt_const.mul (hD true)),
    iteratedDeriv_const_mul_field]
  rfl

/-- Only continuity on the image interval is needed for substitution. -/
theorem Analytic.potential_continuous (h : C.Analytic U) (hp : p ∈ U) (a : ℝ) (i : ℕ) :
    ContinuousOn (C.potential p a i) (C.coordinate p '' StationCellInterval) := by
  let loc (x : ℝ) := ((p.1.2,x),p.1.2.2.1 - x)
  have hloc : Continuous loc :=
    (continuous_const.prodMk continuous_id).prodMk (continuous_const.sub continuous_id)
  refine ContinuousOn.congr (f := fun x => C.timePart i false (loc x) +
    a * C.timePart i true (loc x)) ?_ ?_
  · rintro _ ⟨ξ,hξ,rfl⟩
    have hV (s : Bool) : ContinuousAt (fun x => C.timePart i s (loc x)) (C.coordinate p ξ) :=
      ((h _ hp _ hξ).timePart i s).continuousAt.comp
        (f := loc) (x := C.coordinate p ξ) hloc.continuousAt
    exact ((hV false).add (continuousAt_const.mul (hV true))).continuousWithinAt
  · rintro _ ⟨ξ,hξ,rfl⟩
    exact h.potential hp a i ξ hξ

theorem Analytic.increasing (h : C.Analytic U) (hp : p ∈ U) (hw : 0 < p.2)
    (ξ : ℝ) (hξ : ξ ∈ StationCellInterval) :
    ContDiffAt ℝ ∞ (C.coordinate p) ξ ∧ 0 < deriv (C.coordinate p) ξ := by
  obtain ⟨hs,hd⟩ := h.coordinate hp ξ hξ
  exact ⟨hs,hd.deriv.symm ▸ mul_pos hw (h p hp ξ hξ).positive⟩

theorem Analytic.rate (h : C.Analytic U) (hp : p ∈ U) (ξ : ℝ) (hξ : ξ ∈ StationCellInterval) :
    ContDiffAt ℝ ∞ (C.wave p).rate ξ ∧ (C.wave p).rate ξ * (C.wave p).jac ξ = 1 := by
  have hRate : StationCellRegular U (fun p => (C.wave p).rate) :=
    StationCellRegular.of_analytic (h.wave 0).rate
  exact ⟨hRate.1 p hp ξ hξ,inv_mul_cancel₀ (h p hp ξ hξ).positive.ne'⟩

end QG.Scalar.Measurements.Stations.StationCellCore
