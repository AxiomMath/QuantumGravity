import QG.Scalar.Integration.Splitting.RegisteredDyadicField

/-! The positive group space of `sp:I:qu:matching`, including the singleton partition.
Individual merge and split operations can pass through the free phase. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering

set_option autoImplicit false

variable {c : Constants}

/-- Split families together with the all-singletons phase. -/
def groupFamilies (x : Realized c) : Submodule ℂ (ℝ → x.H.E) :=
  fieldFamilies x ⊔ LinearMap.range
    (show x.H.E →ₗ[ℂ] (ℝ → x.H.E) from {
      toFun := fun v t => x.F.free t v
      map_add' := fun u v => funext fun t => map_add (x.F.free t) u v
      map_smul' := fun z v => funext fun t => map_smul (x.F.free t) z v })

theorem groupFamilies_mem {x : Realized c} {u : ℝ → x.H.E} :
    u ∈ groupFamilies x ↔
      ∃ f ∈ fieldFamilies x, ∃ v : x.H.E, u = fun t => f t + x.F.free t v := by
  rw [groupFamilies, Submodule.mem_sup]
  constructor
  · rintro ⟨f, hf, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨f, hf, v, rfl⟩
  · rintro ⟨f, hf, v, rfl⟩
    exact ⟨f, hf, _, ⟨v, rfl⟩, rfl⟩

theorem groupFamilies_field (x : Realized c) : fieldFamilies x ≤ groupFamilies x :=
  le_sup_left

theorem groupFamilies_free (x : Realized c) (v : x.H.E) :
    (fun t => x.F.free t v) ∈ groupFamilies x :=
  Submodule.mem_sup_right ⟨v, rfl⟩

/-- Check the two possible incoming phases separately. -/
theorem groupFamilies_action {x : Realized c} {out : Bool} {T : Op x.H}
    (h : FieldAction out (fieldFamilies x) (groupFamilies x) T)
    (hf : ∀ v : x.H.E, (fun t => T (x.F.free t v)) ∈ fieldClose out (groupFamilies x)) :
    FieldAction out (groupFamilies x) (groupFamilies x) T := by
  intro u hu
  obtain ⟨f, h₁, v, rfl⟩ := groupFamilies_mem.mp hu
  simp only [map_add]
  exact (fieldClose out (groupFamilies x)).add_mem (h f h₁) (hf v)

/-- Both signed actions before removing the free component. -/
def GroupPair (x : Realized c) (out : Bool) (U : Unitary x.H x.H) : Prop :=
  FieldAction out (groupFamilies x) (groupFamilies x) (unitaryOp U) ∧
    FieldAction out (groupFamilies x) (groupFamilies x) (unitaryOp U.symm)

theorem GroupPair.trans {x : Realized c} {out : Bool} {U V : Unitary x.H x.H}
    (hU : GroupPair x out U) (hV : GroupPair x out V) :
    GroupPair x out (U.trans V) :=
  ⟨hV.1.mul hU.1, hU.2.mul hV.2⟩

end QG.Scalar.Integration.RegisteredSplitting
