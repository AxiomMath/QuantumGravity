import QG.Scalar.BlackHoles.Binding.Occupation.RadialPasting
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-! The radial redistribution preserves the scalar sign and both physical
actions on the angular variables, including the real structure. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.RadialTiles

variable {ι : Type} {V : Set Space3} (D : RadialTiles ι V) (f : Amp)

theorem sign : signAmp (D.move f) = D.move (signAmp f) := by
  funext k a
  by_cases h : k ∈ ⋃ i, D.target i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    by_cases ha : a = sc <;> simp [move, paste_of_mem _ _ D.disjoint_target _ hi, signAmp, ha, dilate]
  · simp [signAmp, move, paste_of_notMem _ _ _ h]

theorem mate : realMate (D.move f) = D.move (realMate f) := by
  funext k a
  by_cases h : k ∈ ⋃ i, D.target i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hi' := (D.radial i (-k) k (norm_neg _)).mpr hi
    simp only [realMate, move, paste_of_mem _ _ D.disjoint_target _ hi,
      paste_of_mem _ _ D.disjoint_target _ hi', dilate, smul_neg, map_mul, Complex.conj_ofReal]
  · have h' : -k ∉ ⋃ i, D.target i := by
      intro hn
      obtain ⟨i, hi⟩ := mem_iUnion.mp hn
      exact h (mem_iUnion.mpr ⟨i, (D.radial i (-k) k (norm_neg _)).mp hi⟩)
    simp [realMate, move, paste_of_notMem _ _ _ h, paste_of_notMem _ _ _ h']

theorem rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    transformAmp A (D.move f) = D.move (transformAmp A f) := by
  funext k a
  let q := (A.L.symm (nullVec k)).2
  have hq : ‖q‖ = ‖k‖ := by
    unfold q
    rw [vacancyLorentzRotation_inverse_apply A hA]
    exact LinearIsometryEquiv.norm_map _ _
  by_cases h : k ∈ ⋃ i, D.target i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hi' := (D.radial i q k hq).mpr hi
    unfold move
    rw [paste_of_mem _ _ D.disjoint_target _ hi, ← transform_dilate A (D.positive i)]
    unfold q at hi'
    simp only [transformAmp, paste_of_mem _ _ D.disjoint_target f hi']
  · have h' : q ∉ ⋃ i, D.target i := by
      intro hn
      obtain ⟨i, hi⟩ := mem_iUnion.mp hn
      exact h (mem_iUnion.mpr ⟨i, (D.radial i q k hq).mp hi⟩)
    unfold q at h'
    rcases a with ⟨a,b⟩ | ⟨⟩ <;>
      simp [transformAmp, move, paste_of_notMem _ _ _ h, paste_of_notMem _ _ _ h']

end QG.Scalar.Binding.RadialTiles
