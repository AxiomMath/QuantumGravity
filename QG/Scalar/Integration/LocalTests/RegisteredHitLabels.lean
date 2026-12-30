import QG.Scalar.Integration.LocalTests.RegisteredHitRestrict

/-! Ordered occupation of a finite list of modes. Each slot either
carries its specified mode or belongs to their common orthogonal
complement. The occupation cut retains at least sixteen mode slots. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

set_option autoImplicit false

variable {d n : ℕ}

def hitSlots (a : Fin n → Option (Fin d)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (a i).isSome

abbrev HitLabel (n d : ℕ) :=
  {a : Fin n → Option (Fin d) // 16 ≤ (hitSlots a).card}

def HitFactor (e : Fin d → HitLeg) : Option (Fin d) → HitLeg → Prop
  | some j, f => f = e j
  | none, f => ∀ j, ⟪e j,f⟫_ℂ = 0

def hitSummand (e : Fin d → HitLeg) (a : HitLabel n d) : Submodule ℂ (HitTuple n) :=
  Submodule.span ℂ {u | ∃ f : Fin n → HitLeg, (∀ i, HitFactor e (a.val i) (f i)) ∧ u = hitProduct f}

/-- The closed occupation cut on the ordered n-leg space, before
restricting to symmetric transverse waves. -/
def hitOccupied (e : Fin d → HitLeg) (n : ℕ) : Submodule ℂ (HitTuple n) :=
  (⨆ a : HitLabel n d, hitSummand e a).topologicalClosure

private theorem hitFactor_inner {e : Fin d → HitLeg} (he : Orthonormal ℂ e)
    {j k : Option (Fin d)} (h : j ≠ k) {f g : HitLeg}
    (hf : HitFactor e j f) (hg : HitFactor e k g) : ⟪f,g⟫_ℂ = 0 := by
  cases j with
  | none =>
    cases k with
    | none => exact (h rfl).elim
    | some k =>
      rw [show g = e k from hg, ← inner_conj_symm]
      rw [show ⟪e k,f⟫_ℂ = 0 from hf k, map_zero]
  | some j =>
    rw [show f = e j from hf]
    cases k with
    | none => exact hg j
    | some k =>
      rw [show g = e k from hg]
      exact he.inner_eq_zero (fun hjk => h (congrArg some hjk))

theorem hitSummand_orthogonal {e : Fin d → HitLeg} (he : Orthonormal ℂ e)
    (a b : HitLabel n d) (hab : a ≠ b) :
    ∀ u ∈ hitSummand e a, ∀ v ∈ hitSummand e b, ⟪u,v⟫_ℂ = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show a.val ≠ b.val from fun h => hab (Subtype.ext h))
  intro u hu v hv
  unfold hitSummand at hu hv
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨f, hf, rfl⟩ := hu
    obtain ⟨g, hg, rfl⟩ := hv
    rw [hitProduct_inner]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hitFactor_inner he hi (hf i) (hg i))
  | zero_left => exact inner_zero_left _
  | zero_right => exact inner_zero_right _
  | add_left _ _ _ _ _ _ h h' => rw [inner_add_left, h, h', add_zero]
  | add_right _ _ _ _ _ _ h h' => rw [inner_add_right, h, h', add_zero]
  | smul_left _ _ _ _ _ h => rw [inner_smul_left, h, mul_zero]
  | smul_right _ _ _ _ _ h => rw [inner_smul_right, h, mul_zero]

end QG.Scalar.Integration.RegisteredNearby
