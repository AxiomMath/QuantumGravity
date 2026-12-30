import QG.Scalar.Measurements.Laboratory.ExchangeSymmetry
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

/-! Low-number fixation for the physical laboratory exchange. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH Canonical.BindingRanges
open QG.Scalar.Binding.BindingPhysicalInsert (PlansAtRadius embedding)
open QG.Scalar.Binding.BindingPhysicalSource (SourceAtRadius)
open QG.Scalar.Binding.BindingChainAssembly (lowNumber vacancy_lowNumber_zero)
open private lowNumber_eq_zero_of_waves from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private lowNumber_vacuum from QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type}
  (P : ι → PlansAtRadius 2) (Q : ι → SourceAtRadius (x := x) 2)
  (h : ∀ i (u : (Q i).space), ∃ I : Set ℝ, ∃ V : Vacancy x I,
    V.reads (embedding (P i) (Q i) u))

include h

/-- Both terms of each difference vanish in sectors zero through two. -/
theorem differences_low : ∀ d ∈ differences P Q, lowNumber x d = 0 := by
  rintro _ ⟨i, u, rfl⟩
  have hSource := (QG.Scalar.Binding.BindingFixedSource.mem_source_iff x u.val).mp
    ((Q i).positiveNumber u.property)
  have hLow : lowNumber x u.val = 0 :=
    lowNumber_eq_zero_of_waves (fun n hn => hSource n (by omega))
  obtain ⟨I, V, hRead⟩ := h i u
  rw [map_sub, hLow, vacancy_lowNumber_zero V hRead, sub_zero]

private theorem differences_inner_low (v : x.H.E) :
    ∀ d ∈ differences P Q, ⟪d, lowNumber x v⟫_ℂ = 0 := by
  intro d hd
  have hAdj : (lowNumber x).adjoint = lowNumber x :=
    (x.F.number.symm _ measurableSet_Iic).adjoint_eq
  rw [← (lowNumber x).adjoint_inner_left, hAdj, differences_low P Q h d hd, inner_zero_left]

theorem differences_vacuum : ∀ d ∈ differences P Q, ⟪d, x.F.o⟫_ℂ = 0 := by
  simpa only [lowNumber_vacuum (x := x)] using differences_inner_low P Q h x.F.o

theorem exchange_low (v : x.H.E) :
    exchange (differences P Q) (lowNumber x v) = lowNumber x v :=
  exchange_fixes _ (differences_inner_low P Q h v)

end QG.Scalar.Measurements.Laboratory
