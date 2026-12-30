import QG.Recognition.Vacuum
import QG.Recognition.Smoothing
import QG.Recognition.Charges

/-! A continuum with the prescribed two kernels and one simultaneous
onto registration, before verifying the comparison clauses. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {A : Arrays hbar} {k : Gram Label} {l : Extension}

theorem realizeColumns (D : Dynamics H hbar) (ht : Total D.S.column)
    (hc : ∀ v, Continuous fun z => D.S.act (.disp z) v)
    (hu : ∀ v, Continuous fun t => D.S.act (.wait t) v) (hk : D.S.sigma = sigma)
    (E : EndAction D.S l) (B : Spectral H Four)
    (hb : B.P coneᶜ = 0) (hv : ∀ a v, E.V a v = B.bounded (character hbar a) v)
    (he : ∀ s, MeasurableSet s → D.energy.P s = B.P (Prod.fst ⁻¹' s))
    (J : ∀ i, Unitary (A.H i) H) (hj : ColumnLimits A.net D.S J)
    (h : Tests A (Matrix.gram ℂ D.S.column) l) :
    ∃ (C : Continuum hbar) (J' : ∀ i, Unitary (A.H i) C.H),
      C.kernel = Matrix.gram ℂ D.S.column ∧ C.extended = l ∧ ColumnLimits A.net C.D.S J' := by
  obtain ⟨hs, hf, hi⟩ := ofK2 D ht hu h.vacuumFields
  let C : Continuum hbar := {
    H := H
    D := D
    skew := hk
    zeroLabel := zeroFromExtension ht h.momentum E
    strong := hc
    irreducible := hi
    generators := hf
    simple := hs
    core := (coreIffLaws D ht).mpr h.energy.2
    charge := B
    future := hb
    energy := he
    V := E.V
    translates := hv
    groupLaw := E.law
    stronglyContinuous := E.strong
    time := E.time
    normal := globalConsistency _ }
  refine ⟨C, J, rfl, ?_, hj⟩
  have hx (w : Extended) : C.column w = E.x w := by
    induction w with
    | nil => exact (E.old_eq []).symm
    | cons b w ih =>
      cases b with
      | inl z => exact (congrArg (D.S.act (.disp z)) ih).trans (E.disp z w)
      | inr a => exact (congrArg (E.V a) ih).trans (E.shift a w)
  ext u v
  rw [Continuum.extended, Matrix.gram_apply, hx, hx, E.gram]

theorem assembleContinuum (S : System Label H.E hbar) (ht : Total S.column)
    (hc : ∀ v, Continuous fun z => S.act (.disp z) v)
    (hu : ∀ v, Continuous fun t => S.act (.wait t) v) (hk : S.sigma = sigma)
    (J : ∀ i, Unitary (A.H i) H) (hj : ColumnLimits A.net S J)
    (h : Tests A (Matrix.gram ℂ S.column) l) :
    ∃ (C : Continuum hbar) (J' : ∀ i, Unitary (A.H i) C.H),
      C.kernel = Matrix.gram ℂ S.column ∧ C.extended = l ∧ ColumnLimits A.net C.D.S J' := by
  obtain ⟨E⟩ := extendTranslations S ht h.momentum
  obtain ⟨B, hb, hv⟩ := jointResolution ht E h.momentum.2.2.2.2.2
  choose field stone using fieldSpectrum hj ht hc hk
  let D : Dynamics H hbar := {
    S := S
    energy := (marginal B measurable_fst).spectral
    positive := positiveMarginal B hb
    zero := stationaryZero _ _ (marginalWait E B hv)
    wait := marginalWait E B hv
    field := field
    stone := stone }
  exact realizeColumns D ht hc hu hk E B hb hv (fun _ _ => rfl) J hj h

theorem continuumOfTests (h : Tests A k l) :
    ∃ (C : Continuum hbar) (J : ∀ i, Unitary (A.H i) C.H),
      C.kernel = k ∧ C.extended = l ∧ ColumnLimits A.net C.D.S J := by
  obtain ⟨J, hj⟩ := identifiedColumns h.continuity
  have hg : Matrix.gram ℂ (reconstruct h.continuity).column = k :=
    Matrix.ext (reconstructedGram h.continuity)
  obtain ⟨C, J', he, hl, ht⟩ :=
    assembleContinuum (A := A) (H := physicalHilbert h.continuity) (l := l)
      (reconstruct h.continuity) (reconstructedTotal h.continuity)
      (fun v => (orbitTest h.continuity v).1) (fun v => (orbitTest h.continuity v).2)
      rfl J hj (Eq.mpr (congrArg (fun g => Tests A g l) hg) h)
  exact ⟨C, J', he.trans hg, hl, ht⟩

end QG.Recognition
