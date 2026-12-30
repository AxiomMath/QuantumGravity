import QG.Scalar.Scattering.Trees.Expansion.FastTreeFamilies

/-! The scalar parity at a mixed leaf forces its internal leg
to be scalar. This gives the required bound on small tensor daughters
from the species of the external packets alone. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

def FastTreeFork.Even (F : FastTreeFork) (s : Spins 7) : Prop :=
  ((if s F.fst = sc then 1 else 0 : ℕ) + (if s F.snd = sc then 1 else 0) +
    (if s F.parent = sc then 1 else 0)) % 2 = 0

namespace FastTreeLayout

/-- External scalar and tensor occupations together with the two
endpoint parities imply the improved bound on the leaves. -/
structure Channel (L : FastTreeLayout) : Prop where
  left : L.left.fst ≠ L.left.snd
  right : L.right.fst ≠ L.right.snd
  fits : ∀ s : Spins 7, (∀ i, s (L.input i) = sc) → (∀ i, s (L.output i) ≠ sc) →
    L.left.Even s → L.right.Even s → L.Fits s

theorem paired_channel : paired.Channel :=
  ⟨by decide,by decide,fun s _ _ _ _ => paired_fits s⟩

private theorem mixed_internal {s : Spins 7} (h₂ : s 2 = sc) (h₃ : s 3 ≠ sc) (outer : Bool)
    (h : (mixed outer).left.Even s) : s 0 = sc := by
  by_contra h₀
  cases outer <;> simp [FastTreeFork.Even,mixed,h₂,h₃,h₀] at h

theorem mixed_channel (outer : Bool) : (mixed outer).Channel := by
  refine ⟨by cases outer <;> decide,by cases outer <;> decide,?_⟩
  intro s hu hv h _
  exact mixed_fits outer (mixed_internal (hu 0) (hv 0) outer h)

theorem crossed_channel (outer : Bool) : (crossed outer).Channel := by
  refine ⟨by cases outer <;> decide,by cases outer <;> decide,?_⟩
  intro s hu hv h h'
  refine crossed_fits outer (mixed_internal (hu 0) (hv 0) outer h) ?_
  have h₄ : s 4 = sc := hu 1
  have h₅ : s 5 ≠ sc := hv 1
  by_contra h₁
  simp [FastTreeFork.Even,crossed,h₄,h₅,h₁] at h'

end FastTreeLayout

end QG.Scalar.Scattering
