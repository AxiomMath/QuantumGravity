import QG.Geometry.Constraints.Taylor

/-! Representing a point of a smaller phase plane on any larger resolution.
The basis of the larger resolution may be rotated relative to the smaller one. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

variable {n g s g' s' : ℕ} {B : Resolution g s} {B' : Resolution g' s'}

theorem modes_mono (m : Modes) (hg : g ≤ g') (hs : s ≤ s') :
    m.span g s ≤ m.span g' s' := by
  apply Submodule.span_mono
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Or.inl ⟨Fin.castLE hg i, rfl⟩
  · exact Or.inr ⟨Fin.castLE hs i, rfl⟩

theorem liftLabel_exists (B : Resolution g s) (z : Label) :
    (∃ x, liftLabel B x = z) ↔ z.1 ∈ B.modes.span g s ∧ z.2 ∈ B.modes.span g s := by
  rw [← B.initial, Submodule.mem_span_range_iff_exists_fun,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.1.ofLp, rfl⟩, ⟨x.2.ofLp, rfl⟩⟩
  · rintro ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
    exact ⟨(WithLp.toLp 2 q, WithLp.toLp 2 p), Prod.ext hq hp⟩

theorem liftLabel_extend (h : B.modes.span g s ≤ B'.modes.span g' s') (x : Phase (g+s)) :
    ∃ y, liftLabel B x = liftLabel B' y := by
  obtain ⟨hq, hp⟩ := (liftLabel_exists B (liftLabel B x)).mp ⟨x, rfl⟩
  exact (liftLabel_exists B' _).mpr ⟨h hq, h hp⟩ |>.imp (fun _ => Eq.symm)

def complexPoint (x y : Phase n) (i : Variable n) : ℂ := ⟨phaseCoord x i, phaseCoord y i⟩

@[simp] theorem phasePart_re (x y : Phase n) : phasePart Complex.re (complexPoint x y) = x := by
  simp [phasePart, complexPoint, phaseCoord]

@[simp] theorem phasePart_im (x y : Phase n) : phasePart Complex.im (complexPoint x y) = y := by
  simp [phasePart, complexPoint, phaseCoord]

/-- One extension independent of constants, chart, series, cutoff and
the presentations chosen for the two polynomials. -/
theorem jets_extend (h : B.modes.span g s ≤ B'.modes.span g' s')
    (z : Variable (g+s) → ℂ) :
    ∃ w, part B Complex.re z = part B' Complex.re w ∧
      part B Complex.im z = part B' Complex.im w ∧
      ∀ {c : Constants} {C : Chart c} {b : Series} {d : ℕ}
        {p : SymbolPoly (g+s)} {q : SymbolPoly (g'+s')},
        Jet C b B d p → Jet C b B' d q → polynomialValue p z = polynomialValue q w := by
  obtain ⟨x, hx⟩ := liftLabel_extend h (phasePart Complex.re z)
  obtain ⟨y, hy⟩ := liftLabel_extend h (phasePart Complex.im z)
  have hr : part B Complex.re z = part B' Complex.re (complexPoint x y) := by
    change _ = liftLabel B' (phasePart Complex.re _)
    rw [phasePart_re]
    exact hx
  have hi : part B Complex.im z = part B' Complex.im (complexPoint x y) := by
    change _ = liftLabel B' (phasePart Complex.im _)
    rw [phasePart_im]
    exact hy
  exact ⟨complexPoint x y, hr, hi, fun hp hq => jet_restrict hp hq hr hi⟩

end QG.Geometry
