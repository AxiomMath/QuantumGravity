import QG.Scalar.Scattering.Products.OrderedDivision

/-! The vacuum and one-mark coefficients of the normalized ordered field columns. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x}
variable {f : Factors x} {w : Field x} {z : Residues p f w}

/-- With no marks, the division has just its vacuum coefficient. -/
theorem fieldDivided_zero (M : Ends z) (j : Fin 0 → MarkKind) (t : ℝ) (g : Fin 0 → Amp) :
    M.C 0 j t (invariant c (productLabel g)) = x.o := by
  obtain ⟨a, b, hab, hNorm⟩ := M.normalized 0 j t g (fun i => Fin.elim0 i)
  have ha : a ∅ = x.o := by
    symm
    simpa [markList, QG.Targets.Evaluates] using (hab ∅).1
  have hb := orderedDivision_empty x.D.S.normalized ha (fun A => (hab A).2)
  have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
  simpa only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, one_smul, huniv, hb] using hNorm

/-- With one mark, vacuum division subtracts precisely the vacuum expectation. -/
theorem fieldDivided_one (M : Ends z) (j : Fin 1 → MarkKind) (t : ℝ) (g : Fin 1 → Amp)
    (hg : Annular (g 0))
    (hGraph : Graph (z.D (j 0) (freeFlight t (z.undo (j 0) (g 0)))) x.o
      (z.vacuum (j 0) (freeFlight t (z.undo (j 0) (g 0))))) :
    let d := z.vacuum (j 0) (freeFlight t (z.undo (j 0) (g 0)))
    M.C 1 j t (invariant c (productLabel g)) = d - ⟪x.o,d⟫_ℂ • x.o := by
  classical
  dsimp only
  let h : Fin 1 → Amp := fun i => freeFlight t (z.undo (j i) (g i))
  obtain ⟨a, b, hab, hNorm⟩ := M.normalized 1 j t g (fun i => by fin_cases i; exact hg)
  have ha : a ∅ = x.o := by
    symm
    simpa [markList, QG.Targets.Evaluates] using (hab ∅).1
  have hb := orderedDivision_empty x.D.S.normalized ha (fun A => (hab A).2)
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
  have hMarkList : markList z j h ({0} : Finset (Fin 1)) = [z.D (j 0) (h 0)] := by
    simp [markList]
  have hEval : QG.Targets.Evaluates [z.D (j 0) (h 0)] x.o (a {0}) := by
    rw [← hMarkList]
    exact (hab {0}).1
  obtain ⟨v, hv, hvOut⟩ := hEval
  obtain ⟨hdDom, hdOut⟩ := hGraph
  have hEq : v = (⟨x.o, hdDom⟩ : (z.D (j 0) (h 0)).domain) := Subtype.ext hv.symm
  have haOne : a {0} = z.vacuum (j 0) (h 0) := by
    rw [← hvOut, hEq]
    exact hdOut
  have hOne := (hab ({0} : Finset (Fin 1))).2
  have hPowerset : ({0} : Finset (Fin 1)).powerset = {∅, {0}} := by
    ext U
    simp [Finset.subset_singleton_iff]
  rw [hPowerset, Finset.sum_insert (by simp), Finset.sum_singleton,
    ha, x.D.S.normalized, Finset.sdiff_empty, Finset.sdiff_self, one_smul, hb] at hOne
  rw [Nat.factorial_one, Nat.cast_one, Real.sqrt_one, one_smul, huniv] at hNorm
  rw [hNorm, eq_sub_iff_add_eq.mpr hOne, haOne]

/-- The derivative field supplies the graph on an annular transported label. -/
theorem fieldDivided_one_of_incident_annular (M : Ends z) (j : Fin 1 → MarkKind) (t : ℝ)
    (g : Fin 1 → Amp) (hg : Annular (g 0))
    (hu : Annular (freeFlight t (z.undo (j 0) (g 0)))) :
    let d := z.vacuum (j 0) (freeFlight t (z.undo (j 0) (g 0)))
    M.C 1 j t (invariant c (productLabel g)) = d - ⟪x.o,d⟫_ℂ • x.o :=
  fieldDivided_one M j t g hg (z.derivative (j 0) _ hu)

end QG.Scalar.Scattering
