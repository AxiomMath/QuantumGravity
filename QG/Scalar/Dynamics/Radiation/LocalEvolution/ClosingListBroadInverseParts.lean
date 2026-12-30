import QG.Scalar.Integration.LocalTests.RegisteredColourInstallation

/-! Inverse readback on the installed pieces and their dyadic energy ranges. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private outerDyadicBoundary_succ outerDyadicBoundary_pos
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs

set_option autoImplicit false

/-- Reversing an installed unitary acts by the local inverse on each
reducing piece and fixes the projected complement. -/
theorem broad_inverse_parts {H : Hilbert} (E : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (Q : Unitary H H) (A : ℕ → Unitary H H)
    (hReduce : ∀ j v, E.P (J j) (A j v) = A j (E.P (J j) v))
    (hOn : ∀ j v, Q (E.P (J j) v) = A j (E.P (J j) v))
    (hOff : ∀ v, Q (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) :
    (∀ j v, E.P (J j) (Q.symm (E.P (J j) v)) = Q.symm (E.P (J j) v) ∧
      Q.symm (E.P (J j) v) = (A j).symm (E.P (J j) v)) ∧
    ∀ v, Q.symm (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v := by
  refine ⟨?_, fun v => Q.injective ((Q.apply_symm_apply _).trans (hOff v).symm)⟩
  intro j v
  let P := E.P (J j)
  let w := (A j).symm (P v)
  have hIdem : P (P v) = P v := by
    simpa only [inter_self, mul_apply_eq_comp] using
      (DFunLike.congr_fun (E.inter (J j) (J j) (hJ j) (hJ j)) v).symm
  have hAw : A j w = P v := (A j).apply_symm_apply _
  have hw : P w = w := by
    apply (A j).injective
    exact (hReduce j w).symm.trans ((congrArg P hAw).trans (hIdem.trans hAw.symm))
  have hInv : Q.symm (P v) = w := by
    apply Q.injective
    calc
      Q (Q.symm (P v)) = P v := Q.apply_symm_apply _
      _ = A j w := hAw.symm
      _ = Q w := by simpa only [show E.P (J j) w = w from hw] using (hOn j w).symm
  change P (Q.symm (P v)) = Q.symm (P v) ∧ Q.symm (P v) = w
  exact ⟨by rw [hInv, hw], hInv⟩

/-- The boundary inverse reverses the right, left and full flows. -/
theorem broad_boundary_inverse {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C B : ℝ} (D : Blocks c s visible first stage K near T C B) (j : ℕ) (t : ℝ) :
    (D.boundary j t).symm =
      (((D.right j).flow t).trans ((D.left j).flow t)).trans ((D.full j).flow (-t)) := by
  simp only [Blocks.boundary, Blocks.diagonal, LinearIsometryEquiv.symm_trans,
    Interval.inverse, neg_neg]

/-- A slab or boundary window containing an energy above the first cut
is contained in a factor-two band around that energy. -/
theorem broad_dyadic_parts {B : ℝ} (hB : 0 < B) (j : ℕ) (d : ℝ) (hd : B ≤ d) :
    (d ∈ rareReturn_outerDyadicSlab B j → rareReturn_outerDyadicSlab B j ⊆ Icc (d/2) (2*d)) ∧
    (d ∈ rareReturn_outerDyadicBoundaryWindow B j →
      rareReturn_outerDyadicBoundaryWindow B j ⊆ Icc (d/2) (2*d)) := by
  constructor
  · cases j with
    | zero =>
      intro h
      exact (hd.not_gt h).elim
    | succ j =>
      rintro ⟨hdLow, hdHigh⟩ v ⟨hvLow, hvHigh⟩
      rw [outerDyadicBoundary_succ] at hdHigh hvHigh
      exact ⟨by linarith only [hdHigh, hvLow], by linarith only [hdLow, hvHigh]⟩
  · rintro ⟨hdLow, hdHigh⟩ v ⟨hvLow, hvHigh⟩
    have hCut := (outerDyadicBoundary_pos hB j).le
    exact ⟨by linarith only [hdHigh, hvLow, hCut], by linarith only [hdLow, hvHigh, hCut]⟩

end QG.Scalar.Dynamics.Radiation
