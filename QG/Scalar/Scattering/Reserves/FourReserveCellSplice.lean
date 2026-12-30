import QG.Scalar.Scattering.Reserves.FourReserveAxialClasses
import QG.Scalar.Scattering.Reserves.ReserveExcludedPolar
import QG.Scalar.Scattering.Reserves.ReserveSpliceIdentities
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBasis

/-! The complex cell completion using the prescribed retained polar and the
two installed four-leg reserve sequences. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open CellReserve LogMass RadialDelay UpperClock
open BindingSourceBundle (InternalFibre)

namespace ReserveSpliceData

/-- Supply the exact polar and its initial projection from the two cell
projections with their common reserve removed. -/
def ofCellPolar {H : Hilbert} (X₁ X₂ R : Op H)
    (h₁ : IsStarProjection X₁) (h₂ : IsStarProjection X₂) (hR : IsStarProjection R)
    (h₁R : X₁ * R = R) (h₂R : X₂ * R = R) {a : ℝ} (ha : 0 < a)
    (first second : ℕ → H.E)
    (hfirst : Orthonormal ℂ first) (hsecond : Orthonormal ℂ second)
    (hfirstR : ∀ i, R (first i) = first i) (hsecondR : ∀ i, R (second i) = second i)
    (hcross : ∀ i k, ⟪first i, second k⟫_ℂ = 0) : ReserveSpliceData ℂ H.E := by
  let spec := reserveExcludedPolar_spec X₁ X₂ R h₁ h₂ hR h₁R h₂R ha
  exact
    { trial := X₁
      target := X₂
      reserve := R
      retained := goodOverlap (X₁-R) (X₂-R) (reserveExcludedProjection h₁ hR h₁R)
        (reserveExcludedProjection h₂ hR h₂R) a
      polar := fittedPartial (X₁-R) (X₂-R) (reserveExcludedProjection h₁ hR h₁R)
        (reserveExcludedProjection h₂ hR h₂R) a
      trial_proj := h₁
      target_proj := h₂
      reserve_proj := hR
      retained_proj := spec.1
      trial_reserve := h₁R
      trial_retained := spec.2.1
      target_reserve := h₂R
      retained_reserve := spec.2.2.1
      polar_initial := spec.2.2.2.1
      polar_target := spec.2.2.2.2.1
      polar_reserve := spec.2.2.2.2.2
      first := first
      second := second
      first_orthonormal := hfirst
      second_orthonormal := hsecond
      first_reserve := hfirstR
      second_reserve := hsecondR
      first_second := hcross }

open private partial_mul_initial from QG.Scalar.Scattering.Reserves.ReserveSplice

/-- Once both full cell ranges lie in a class, the completed cell map
has source and output in that same class. -/
theorem splice_reduces_class {H : Hilbert} (D : ReserveSpliceData ℂ H.E) (C : Op H)
    (hC : IsStarProjection C) (h₁ : C * D.trial = D.trial) (h₂ : C * D.target = D.target) :
    D.splice * C = D.splice ∧ C * D.splice = D.splice := by
  have hLX : D.splice * D.trial = D.splice :=
    partial_mul_initial D.trial_proj D.splice_initial
  have hZL : D.target * D.splice = D.splice := by
    rw [← D.splice_final, mul_assoc, D.splice_initial, hLX]
  have h₁' : D.trial * C = D.trial := by
    simpa only [star_mul, hC.isSelfAdjoint.star_eq, D.trial_proj.isSelfAdjoint.star_eq] using
      congrArg star h₁
  constructor
  · calc
      D.splice * C = (D.splice * D.trial) * C := by rw [hLX]
      _ = D.splice := by rw [mul_assoc, h₁', hLX]
  · calc
      C * D.splice = C * (D.target * D.splice) := by rw [hZL]
      _ = D.splice := by rw [← mul_assoc, h₂, hZL]

end ReserveSpliceData

/-- The separable Hilbert carrier of the installed Cartesian internal columns. -/
abbrev internalFibreHilbert : Hilbert where
  E := InternalFibre
  separable := BindingSourceBasis.internalSeparable

set_option maxHeartbeats 600000 in
/-- At almost every eligible total, the two installed four-leg sequences
complete the exact polar in the specified physical class. The three input
projections are the trial and free cell projections and their common reserve,
already restricted to this class. -/
theorem ae_exists_fourReserveCellSplice (c : Constants) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) (s : ℤ) (odd : Bool) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      ∀ (X₁ X₂ R : Op internalFibreHilbert)
        (h₁ : IsStarProjection X₁) (h₂ : IsStarProjection X₂) (hR : IsStarProjection R)
        (h₁R : X₁ * R = R) (h₂R : X₂ * R = R),
      let C := (physicalAxialAction P).classProjection (-s) odd
      C * X₁ = X₁ → C * X₂ = X₂ →
      (∀ right k, let u := fourReserveInternalColumn c M ϑ j right s odd k P; R u = u) →
      let hX := reserveExcludedProjection h₁ hR h₁R
      let hZ := reserveExcludedProjection h₂ hR h₂R
      ∃ L : Op internalFibreHilbert,
        L.adjoint * L = X₁ ∧ L * L.adjoint = X₂ ∧ L * C = L ∧ C * L = L ∧
        L * goodOverlap (X₁-R) (X₂-R) hX hZ a = fittedPartial (X₁-R) (X₂-R) hX hZ a := by
  filter_upwards [ae_fourReserveInternalColumn_orthonormal c M ϑ j] with P hP hE
  intro X₁ X₂ R h₁ h₂ hR h₁R h₂R C hC₁ hC₂ hr
  let : TopologicalSpace.SeparableSpace internalFibreHilbert.E := internalFibreHilbert.separable
  let D := ReserveSpliceData.ofCellPolar X₁ X₂ R h₁ h₂ hR h₁R h₂R ha
    (fun k => fourReserveInternalColumn c M ϑ j false s odd k P)
    (fun k => fourReserveInternalColumn c M ϑ j true s odd k P)
    ((hP hE).1 false s odd) ((hP hE).1 true s odd) (hr false) (hr true)
    ((hP hE).2 s s odd odd)
  have hC := (physicalAxialAction P).classProjection_isStarProjection (-s) odd
  obtain ⟨hLC, hCL⟩ := D.splice_reduces_class C hC hC₁ hC₂
  refine ⟨D.splice, D.splice_initial, D.splice_final, hLC, hCL, ?_⟩
  exact D.splice_retained

end QG.Scalar.Scattering
