import QG.Scalar.Integration.Splitting.RegisteredBoundedDyadic
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

/-! Exact fixed vectors from the kernels of the installed bounded dyadic pieces. -/

noncomputable section

open MeasureTheory NormedSpace Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private exp_fixed_of_apply_zero from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationColourMotion

set_option autoImplicit false

local instance fixedOpAlgebra {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem fixed_of_spectral_parts {H : Hilbert} (E : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hDisjoint : Pairwise fun i j => Disjoint (J i) (J j))
    (Q : Unitary H H) (v : H.E)
    (hPiece : ∀ j, Q (E.P (J j) v) = E.P (J j) v)
    (hOff : Q (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) : Q v = v := by
  let D := ⋃ j, J j
  have hSum := E.add J hJ hDisjoint v
  have hOn : Q (E.P D v) = E.P D v :=
    ((hSum.mapL (unitaryOp Q)).congr_fun fun j => (hPiece j).symm).unique hSum
  have hDecomp : E.P D v + E.P Dᶜ v = v :=
    outer_projection_compl E (MeasurableSet.iUnion hJ) v
  calc
    Q v = Q (E.P D v + E.P Dᶜ v) := congrArg Q hDecomp.symm
    _ = v := by rw [map_add, hOn, hOff, hDecomp]

/-- The kernels on the projected components give forward and inverse fixation of the
same bounded dyadic product. -/
theorem outerDyadic_fixed_of_bounded {c : Constants} {B : ℝ} (hB : 0 < B)
    (Kslab full diag : ℕ → Op completedHilbert)
    {G : Spectrum completedHilbert} {U : ℝ → Unitary completedHilbert completedHilbert}
    {C : Unitary completedHilbert completedHilbert} (hU : Stone G U) (t : ℝ)
    (hGraph : ∀ j u w, (base c).F.energy.P (rareReturn_outerDyadicSlab B j) u = u →
      (Graph G.operator u w ↔ Kslab j u = w))
    (hOff : ∀ u, C ((base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ u) =
      (base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ u)
    (hOn : ∀ j u, C ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) u) =
      exp ((-t) • (Complex.I • diag j))
        (exp (t • (Complex.I • full j)) ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) u)))
    (v : completedHilbert.E)
    (hSlab : ∀ j, Kslab j ((base c).F.energy.P (rareReturn_outerDyadicSlab B j) v) = 0)
    (hFull : ∀ j, full j ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) = 0)
    (hDiag : ∀ j, diag j ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) = 0) :
    (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  let E : Spectrum completedHilbert := (base c).F.energy
  obtain ⟨hI, hId, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJ, hJd, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hSlabFixed : U t v = v := by
    refine fixed_of_spectral_parts E _ hI hId (U t) v ?_ ?_
    · intro j
      have hP := outer_projection_of_subset E (hI j) (hI j) Subset.rfl v
      have hKernel := (hGraph j _ 0 hP).mpr (hSlab j)
      exact (rareReturn_outer_stone_fixes_kernel hU hKernel t).1
    · have hEmpty : E.P (∅ : Set ℝ) v = 0 := (lawZero E MeasurableSet.empty v).mp measure_empty
      rw [hCover, compl_univ, hEmpty, map_zero]
  have hBoundaryFixed : C v = v := by
    refine fixed_of_spectral_parts E _ hJ hJd C v ?_ (hOff v)
    intro j
    let w := E.P (rareReturn_outerDyadicBoundaryWindow B j) v
    have hFullFixed : (exp (t • (Complex.I • full j)) : Op completedHilbert) w = w :=
      exp_fixed_of_apply_zero _ w (by
        change t • (Complex.I • full j w) = 0
        rw [show full j w = 0 from hFull j, smul_zero, smul_zero])
    have hDiagFixed : (exp ((-t) • (Complex.I • diag j)) : Op completedHilbert) w = w :=
      exp_fixed_of_apply_zero _ w (by
        change (-t) • (Complex.I • diag j w) = 0
        rw [show diag j w = 0 from hDiag j, smul_zero, smul_zero])
    change C w = w
    exact (hOn j v).trans ((congrArg (exp ((-t) • (Complex.I • diag j)) : Op completedHilbert) hFullFixed).trans
      hDiagFixed)
  have hFixed : (C.trans (U t)) v = v := (congrArg (U t) hBoundaryFixed).trans hSlabFixed
  exact ⟨hFixed, (C.trans (U t)).symm_apply_eq.mpr hFixed.symm⟩

end QG.Scalar.Integration.RegisteredSplitting
