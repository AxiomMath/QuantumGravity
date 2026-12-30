import QG.Scalar.Geometry.MassVariation.MassRayTranslatedCompactness

/-! Uniform spatial convergence from the classification of translated
profiles at centres escaping to infinity. -/

noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel

set_option synthInstance.maxSize 4096

open private scalarOrderSixShift dirichletValue_scalarOrderSixShift from QG.Scalar.Geometry.MassVariation.MassRayStrongShift
open private dirichletWord_value from QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance
open private partialD_add_right from QG.Scalar.Geometry.Dirichlet.VariationOrbit

/-- The actual value of an order-six profile vanishes at the original
spatial end. -/
theorem dirichletValue_six_tendsto_cobounded (u : ScalarCompletion 6) :
    Tendsto (dirichletValue 4 u) (Bornology.cobounded Space3) (𝓝 0) :=
  scalarValue_tendsto (dirichletForget (by decide) u)

private theorem spatialDerivative_add_right (f : Function3) (l : List Axis) (x : Space3) :
    spatialDerivative (fun z => f (z + x)) l = fun z => spatialDerivative f l (z + x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change partialD (spatialDerivative (fun z => f (z + x)) l) i =
      fun z => partialD (spatialDerivative f l) i (z + x)
    rw [ih]
    exact funext (partialD_add_right _ i x)

theorem dirichletValue_six_spatialDerivative_tendsto_cobounded (u : ScalarCompletion 6)
    (l : List Axis) (hl : l.length ≤ 3) :
    Tendsto (spatialDerivative (dirichletValue 4 u) l) (Bornology.cobounded Space3) (𝓝 0) := by
  rw [← dirichletWord_value l (m := 0) (n := 4) (by omega) u]
  exact scalarValue_tendsto (dirichletForget (le_refl 2) (dirichletWord l 2 (by omega) u))

/-- Any sequence with a fixed-size value error and compact spatial
convergence has an escaping translated profile with a nonzero slot. The
same subsequence converges locally through the third spatial derivative. -/
theorem strongAuxiliary_subsequence_of_nonuniform_value
    (u : ℕ → AuxiliarySlot → ScalarCompletion 6) (a : AuxiliarySlot → ScalarCompletion 6)
    {M ε : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) (hε : 0 < ε) (q₀ : AuxiliarySlot) (l₀ : List Axis) (hl₀ : l₀.length ≤ 3)
    (hLocal : ∀ K : Set Space3, IsCompact K → TendstoUniformlyOn
      (fun n => spatialDerivative (dirichletValue 4 (u n q₀)) l₀)
      (spatialDerivative (dirichletValue 4 (a q₀)) l₀) atTop K)
    (hBad : ∀ n, ∃ x, ε ≤ ‖spatialDerivative (dirichletValue 4 (u n q₀)) l₀ x -
      spatialDerivative (dirichletValue 4 (a q₀)) l₀ x‖) :
    ∃ shift : ℕ → Space3, Tendsto shift atTop (Bornology.cobounded Space3) ∧
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ∃ k : ℕ → ℕ, StrictMono k ∧
      ε ≤ ‖spatialDerivative (dirichletValue 4 (v q₀)) l₀ 0‖ ∧
      ∀ (q : AuxiliarySlot) (l : List Axis), l.length ≤ 3 →
        ∀ K : Set Space3, IsCompact K → TendstoUniformlyOn
          (fun n => spatialDerivative (dirichletValue 4 (strongAuxiliaryShift (shift (k n)) (u (k n)) q)) l)
          (spatialDerivative (dirichletValue 4 (v q)) l) atTop K := by
  choose shift hshift using hBad
  have hEscape : Tendsto shift atTop (Bornology.cobounded Space3) := by
    rw [(atTop_basis_Ioi.cobounded_of_norm).tendsto_right_iff]
    intro R _
    have hC := hLocal (Metric.closedBall 0 R) (isCompact_closedBall _ _)
    have hEv := (Metric.tendstoUniformlyOn_iff.mp hC) ε hε
    filter_upwards [hEv] with n hn
    by_contra! hnR
    have hm : shift n ∈ Metric.closedBall (0 : Space3) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt (show ¬ R < ‖shift n‖ from hnR)
    have hclose := hn (shift n) hm
    rw [dist_comm, dist_eq_norm] at hclose
    exact (not_lt_of_ge (hshift n)) hclose
  obtain ⟨v,k,hk,hv⟩ := strongAuxiliaryShift_subsequence_tendstoUniformlyOn u shift hM
  refine ⟨shift,hEscape,v,k,hk,?_ ,hv⟩
  have hlimit := (hv q₀ l₀ hl₀ {0} isCompact_singleton).tendsto_at (mem_singleton (0 : Space3))
  have he (n : ℕ) :
      spatialDerivative (dirichletValue 4 (strongAuxiliaryShift (shift (k n)) (u (k n)) q₀)) l₀ 0 =
      spatialDerivative (dirichletValue 4 (u (k n) q₀)) l₀ (shift (k n)) := by
    change spatialDerivative (dirichletValue 4 (scalarOrderSixShift (shift (k n)) (u (k n) q₀))) l₀ 0 = _
    rw [show ⇑(dirichletValue 4 (scalarOrderSixShift (shift (k n)) (u (k n) q₀))) =
      (fun z => dirichletValue 4 (u (k n) q₀) (z + shift (k n))) from
      funext fun z => dirichletValue_scalarOrderSixShift _ z _, spatialDerivative_add_right]
    simp only [zero_add]
  simp only [he] at hlimit
  have hzero := ((dirichletValue_six_spatialDerivative_tendsto_cobounded (a q₀) l₀ hl₀).comp hEscape).comp
    hk.tendsto_atTop
  have hlim := (hlimit.sub hzero).norm
  simp only [sub_zero] at hlim
  exact ge_of_tendsto hlim (.of_forall fun n => hshift (k n))

end QG.Scalar.Geometry.Dirichlet
