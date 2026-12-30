import QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum

noncomputable section
open Set QG.ScalarModel QG.Boson

namespace QG.Scalar.Fields

open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private projection_sq_hasSum from QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (R : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "row" => responseRetainedVector S C R₀ patch R order

/-- Sum the retained types and dyads at one original price index. -/
def responseRetainedGroup (v : x.H.E) (j : ℕ) : x.H.E :=
  ∑' i : Fin 3 × ℤ, row v (i.1, j, i.2)

/-- Regrouping by the original price index preserves the transported sum
and gives a Parseval identity within each group. -/
theorem response_retained_group (hF : x.F = S.fock c.hbar) (v : x.H.E)
    (U : Unitary x.H x.H) :
    HasSum (fun j => U (responseRetainedGroup S C R₀ patch R order v j))
      (∑' i, U (row v i)) ∧
    ∀ j, HasSum (fun i : Fin 3 × ℤ => ‖row v (i.1, j, i.2)‖ ^ 2)
      (‖responseRetainedGroup S C R₀ patch R order v j‖ ^ 2) := by
  let σ := SpinShellObservable.spectral (responseRetainedObservable c C R₀ patch) S
  let D (j : ℕ) (i : Fin 3 × ℤ) := responseRetainedEvent R order (i.1, j, i.2)
  have hD (j : ℕ) (i : Fin 3 × ℤ) : MeasurableSet (D j i) :=
    responseRetainedEvent_measurable R order _
  have hApart (j : ℕ) : Pairwise (fun i k => Disjoint (D j i) (D j k)) := by
    intro i k hik
    apply responseRetainedEvent_apart R order
    intro h
    exact hik (Prod.ext (congrArg (fun r : ResponseRetainedRow => r.1) h)
      (congrArg (fun r : ResponseRetainedRow => r.2.2) h))
  have hFiber (j : ℕ) : HasSum (fun i : Fin 3 × ℤ => row v (i.1, j, i.2))
      (σ.P (⋃ i, D j i) v) := spectral_hasSum σ (D j) (hD j) (hApart j) v
  have hGroup (j : ℕ) : HasSum (fun i : Fin 3 × ℤ => row v (i.1, j, i.2))
      (responseRetainedGroup S C R₀ patch R order v j) := (hFiber j).summable.hasSum
  constructor
  · let index : ℕ × (Fin 3 × ℤ) ≃ ResponseRetainedRow :=
      { toFun := fun i => (i.2.1, i.1, i.2.2)
        invFun := fun i => (i.2.1, i.1, i.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let T := U.toLinearIsometry.toContinuousLinearMap
    have hFull := (responseRetained_high_split S C R₀ patch R order hF v).mapL T
    have hIndexed : HasSum (fun i : ℕ × (Fin 3 × ℤ) => U (row v (i.2.1, i.1, i.2.2)))
        (∑' i, U (row v i)) := index.hasSum_iff.mpr hFull.summable.hasSum
    exact hIndexed.prod_fiberwise fun j => (hGroup j).mapL T
  · intro j
    rw [(hGroup j).unique (hFiber j)]
    exact projection_sq_hasSum σ (D j) (hD j) (hApart j) v

end QG.Scalar.Fields
