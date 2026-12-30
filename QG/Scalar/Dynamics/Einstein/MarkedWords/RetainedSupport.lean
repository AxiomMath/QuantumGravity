import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedGroup

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Boson

namespace QG.Scalar.Fields

open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (A : ℝ) (order : ResponseRetainedRow ≃ ℕ)

/-- The grouped retained column is the spectral projection onto the
union of the row events at the original price index. -/
theorem response_retained_group_eq_projection (v : x.H.E) (j : ℕ) :
    responseRetainedGroup S C R₀ patch A order v j =
      ((responseRetainedObservable c C R₀ patch).spectral S).P
        (⋃ i : Fin 3 × ℤ, responseRetainedEvent A order (i.1, j, i.2)) v := by
  let D (i : Fin 3 × ℤ) := responseRetainedEvent A order (i.1, j, i.2)
  have hApart : Pairwise (fun i l => Disjoint (D i) (D l)) := by
    intro i l hil
    apply responseRetainedEvent_apart A order
    intro h
    exact hil (Prod.ext (congrArg (fun r : ResponseRetainedRow => r.1) h)
      (congrArg (fun r : ResponseRetainedRow => r.2.2) h))
  exact (spectral_hasSum ((responseRetainedObservable c C R₀ patch).spectral S) D
    (fun _ => responseRetainedEvent_measurable A order _) hApart v).tsum_eq

/-- A nonzero grouped spin wave satisfies a retained test at that price. -/
theorem response_retained_group_support (v : x.H.E) (j n : ℕ) :
    ∀ᵐ k ∂volume, ∀ σ, S.wave n (responseRetainedGroup S C R₀ patch A order v j) k σ ≠ 0 →
      ∃ (i : Fin 3) (l : ℤ), responseRetainedTest c C R₀ patch (i, j, l) k σ := by
  rw [response_retained_group_eq_projection S C R₀ patch A order v j]
  let D : Set (ℝ × (ResponseRetainedRow → Prop)) :=
    ⋃ i : Fin 3 × ℤ, responseRetainedEvent A order (i.1, j, i.2)
  have hD : MeasurableSet D :=
    MeasurableSet.iUnion fun _ => responseRetainedEvent_measurable A order _
  filter_upwards [(responseRetainedObservable c C R₀ patch).event S D hD v n] with k hk σ hσ
  have h := hk σ
  split_ifs at h with he
  · obtain ⟨i, hi⟩ := mem_iUnion.mp he
    exact ⟨i.1, i.2, (responseRetainedEvent_test A order (i.1, j, i.2) hi).2⟩
  · exact (hσ h).elim

end QG.Scalar.Fields
