import QG.Scalar.Integration.SlowRows.RegisteredSlowPrice
import QG.Scalar.Integration.Placement.RegisteredOccupiedMotion
import QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields

/-! The slow annular count cuts are rotation-invariant shell projections. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (legEnergy)
open Canonical.CellRegion (legEnergy_measurable shellSetProjection shellSetProjection_wave)
open Scattering.RadialRegistration (base)
open private fittedLegEnergy_rotate from QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry
open private shellSetProjection_commutes_number from QG.Scalar.Scattering.Reserves.LargeReserveFittedCellFields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private def slowAnnularLegs (c : Constants) (lo hi : ℝ) (k : ℕ) : Set Space3 :=
  legEnergy c ⁻¹' Icc (lo / (r k * Real.sqrt (Real.log (r k)))) (hi / r k)

private theorem slowAnnularLegs_measurable (c : Constants) (lo hi : ℝ) (k : ℕ) :
    MeasurableSet (slowAnnularLegs c lo hi k) := legEnergy_measurable c measurableSet_Icc

private def slowAnnularObservable (c : Constants) (lo hi : ℝ) (k : ℕ) : ShellObservable ℝ :=
  relativeEntry_countBandNumber (slowAnnularLegs c lo hi k) (slowAnnularLegs_measurable c lo hi k)

private def slowAnnularShell (c : Constants) (lo hi : ℝ) (k : ℕ) (A : Set ℝ) (n : ℕ) :
    Set (Shell n) := (slowAnnularObservable c lo hi k).value n ⁻¹' A

private theorem slowAnnularShell_measurable (c : Constants) (lo hi : ℝ) (k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (slowAnnularShell c lo hi k A n) := (slowAnnularObservable c lo hi k).measurable n hA

private theorem slowAnnularShell_perm (c : Constants) (lo hi : ℝ) (k : ℕ) (A : Set ℝ)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (q : Shell n) :
    q ∘ σ ∈ slowAnnularShell c lo hi k A n ↔ q ∈ slowAnnularShell c lo hi k A n := by
  simp only [slowAnnularShell, mem_preimage, (slowAnnularObservable c lo hi k).perm n σ q]

private theorem slowAnnularShell_rotate (c : Constants) (lo hi : ℝ) (k : ℕ) (A : Set ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) (q : Shell n) :
    R ∘ q ∈ slowAnnularShell c lo hi k A n ↔ q ∈ slowAnnularShell c lo hi k A n := by
  simp only [slowAnnularShell, slowAnnularObservable, slowAnnularLegs, mem_preimage,
    relativeEntry_countBandNumber, Function.comp_apply, fittedLegEnergy_rotate]

private theorem slowAnnular_projection_eq (c : Constants) (lo hi : ℝ) (k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ((slowAnnularCount c lo hi k).P A : Op completedHilbert) =
      shellSetProjection (base c) (slowAnnularShell c lo hi k A)
        (slowAnnularShell_measurable c lo hi k hA) (slowAnnularShell_perm c lo hi k A) := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality (base c).F
  intro n
  filter_upwards [(slowAnnularObservable c lo hi k).spectral_event completedSectors A hA n v,
    shellSetProjection_wave (base c) (slowAnnularShell c lo hi k A)
      (slowAnnularShell_measurable c lo hi k hA) (slowAnnularShell_perm c lo hi k A) n v]
    with q hCount hShell
  exact hCount.trans hShell.symm

theorem slow_annular_motion (c : Constants) (lo hi : ℝ) (k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (M : RadialMotion) :
    Function.Commute ((slowAnnularCount c lo hi k).P A) (M.act (base c)) := by
  rw [slowAnnular_projection_eq c lo hi k hA]
  exact shellSetProjection_motion c _ _ _ (slowAnnularShell_rotate c lo hi k A) M

theorem slow_annular_field (c : Constants) (lo hi : ℝ) (k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      ((slowAnnularCount c lo hi k).P A) := by
  rw [slowAnnular_projection_eq c lo hi k hA]
  exact shellSetProjection_field c _ _ _ out

theorem slow_annular_group (c : Constants) (lo hi : ℝ) (k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      ((slowAnnularCount c lo hi k).P A) := by
  rw [slowAnnular_projection_eq c lo hi k hA]
  exact shellSetProjection_group c _ _ _ out

theorem slow_annular_number (c : Constants) (lo hi : ℝ) (k : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (n : ℕ) :
    Commute ((slowAnnularCount c lo hi k).P A)
      ((base c).F.number.P (Iic (n : ℝ)) : Op completedHilbert) := by
  rw [slowAnnular_projection_eq c lo hi k hA]
  exact shellSetProjection_commutes_number (base c) _ _ _ measurableSet_Iic

end QG.Scalar.Integration.RegisteredSplitting
