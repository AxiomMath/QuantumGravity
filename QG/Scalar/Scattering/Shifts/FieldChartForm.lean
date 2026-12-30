import QG.Scalar.Scattering.Shifts.FieldChartAction
import QG.Scalar.Scattering.Shifts.FieldStarForm

/-! Bounded spatial rows between physical spin columns, including their adjoints. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private lowerClock_rawColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

theorem fieldChart_form {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {m l n : ℕ}
    {c : Constants} (x : Realized c) (ϑ : Cutoff)
    (d : FieldChart μ m) (f : FieldChart ν l) (b : Spins n)
    (i : Spins (2+m)) (j : Spins (2+l)) {K : (Shell n × Space3) × Y × X → ℂ}
    (hK : FieldFibreBound (fieldChartBase n) μ ν K)
    (hs : ∀ z y u, K (z,y,u) ≠ 0 → (z.2,u) ∈ d.domain ∧ (z.2,y) ∈ f.domain)
    (out : Bool) :
    FieldStarForm x out (fun u v => ⟪f.coord c n (lowerClock_rawColumn ϑ l n b j v),
      hK.operator (d.coord c n (lowerClock_rawColumn ϑ m n b i u))⟫_ℂ) := by
  have ha := fieldChart_action d f c hK hs out
  have ht := fieldChart_action f d c hK.transpose
    (fun z u y h => (hs z y u (fun h₀ => h (by rw [h₀, map_zero]))).symm) out
  refine ⟨_, ?_, (fieldRawDual x ϑ b j out).comp (ha.comp (fieldRawForward x ϑ b i out)), ?_⟩
  · intro u v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  · simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      hK.adjoint, ContinuousLinearMap.comp_assoc] using
      (fieldRawDual x ϑ b i out).comp (ht.comp (fieldRawForward x ϑ b j out))

end QG.Scalar.Scattering
