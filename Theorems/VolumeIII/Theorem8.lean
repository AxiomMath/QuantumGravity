import QG.Scalar.Integration.RegisteredCommonLaboratory

namespace QG.Theorems

open ScalarModel

/-- Theorem 8 (Volume III, `sp:III:area`). Entropy per unit area lost has sharp limiting
coefficient 1/(4Gℏ) for rare use in a thin outer layer. This is the area conclusion of the
shared construction through Theorem 8. -/
theorem theorem8 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x), Canonical.AreaSlope w e c.G := by
  obtain ⟨x, w, _, e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, area⟩ :=
    Scalar.Integration.Marked.theorems_three_to_eight c
  exact ⟨x, w, e, area⟩

end QG.Theorems
