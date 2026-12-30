import QG.Scalar.Integration.Splitting.RegisteredSplittingPhases
import QG.Scalar.Integration.Splitting.RegisteredSplittingTranslation
import QG.Scalar.Integration.Splitting.RegisteredSplittingHaar
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourVacuum
import QG.Scalar.Scattering.RadialRegistration

/-! The two consecutive spectral averages on a signed physical shell.
Each generator kills the true vacuum, including the adjoint term
and the full complement of the counted annulus. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open Canonical
open Scattering.RadialRegistration (base)
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry
open scoped ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {N : ℕ}

private theorem square_motion (c : Constants) (M : RadialMotion) (s : Set ℝ)
    (hs : MeasurableSet s) :
    Function.Commute (((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P s)
      (M.act (base c)) := by
  let D := relativeEntry_countSquareEnergy c.hbar
  let U (n : ℕ) := D.value n ⁻¹' s
  have hu (n : ℕ) : MeasurableSet (U n) := D.measurable n hs
  have hp (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) :
      k ∘ σ ∈ U n ↔ k ∈ U n := by simp only [U, mem_preimage, D.perm]
  have he : (D.spectral completedSectors).P s =
      CellRegion.shellSetProjection (base c) U hu hp := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [D.spectral_event completedSectors s hs n v,
      CellRegion.shellSetProjection_wave (base c) U hu hp n v] with k h₁ h₂
    exact h₁.trans h₂.symm
  rw [he]
  apply M.op_commute (shellMask_spatiallyEquivariant (base c) U hu hp ?_)
  intro R n k
  simp only [U, mem_preimage, D, relativeEntry_countSquareEnergy, Function.comp_apply,
    LinearIsometryEquiv.norm_map]

private theorem signed_motion (c : Constants) (U : Op completedHilbert)
    (hU : ∀ (y : Space3) (v : completedHilbert.E),
      let T := (completedSectors.fock c.hbar).charge.bounded (character c.hbar (0,y))
      U (T v) = T (U v)) (M : RadialMotion) :
    Function.Commute (Complex.I • wickVertexDyadic_physicalSymmetry completedSectors
      (U + U.adjoint) : Op completedHilbert) (M.act (base c)) := by
  let D := wickVertexDyadic_physicalSymmetry completedSectors (U + U.adjoint)
  obtain ⟨hs, hm, ht, hr⟩ := physical_motion completedSectors c U hU
  intro v
  cases M with
  | sign =>
    change Complex.I • D (completedSectors.sign v) = completedSectors.sign (Complex.I • D v)
    rw [hs, map_smul]
  | mate =>
    change Complex.I • D (completedSectors.mate v) = completedSectors.mate (Complex.I • D v)
    rw [hm, completedSectors.mate_smul, Complex.conj_I, neg_smul, smul_neg]
  | spatial y =>
    let T := (completedSectors.fock c.hbar).charge.bounded (character c.hbar (0,y))
    change Complex.I • D (T v) = T (Complex.I • D v)
    rw [ht y v, map_smul]
  | rotate A hA =>
    change Complex.I • D (completedSectors.boost A v) =
      completedSectors.boost A (Complex.I • D v)
    rw [hr A hA, map_smul]

theorem projected_motion (C : WickVertexCubeFamily N) (c : Constants) (R : WickShellRamp)
    (ρ : ℝ → ℝ) (s ℓ : ℝ) (I : Finset (WickVertexShellCell N))
    (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op completedHilbert)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I
      completedSectors cap F D u v) (M : RadialMotion) :
    Function.Commute (Complex.I • wickVertexDyadic_projectedShell completedSectors
      c.hbar wE wSq (U + U.adjoint) : Op completedHilbert) (M.act (base c)) := by
  have ht := window_spatial C c R ρ s ℓ I completedSectors cap F D U hU
  have hv := signed_motion c U ht M
  have he := average_motion M (base c).F.energy (fun _ h => M.energy_commute h)
    wE _ hv
  exact average_motion M _ (square_motion c M) wSq _ he

private theorem band_vacuum {H : Hilbert} (S : Sectors H) {ann : Set Space3}
    (ha : MeasurableSet ann) :
    ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio 1) S.vac = S.vac := by
  apply S.ext
  intro n
  have h := (relativeEntry_countBandNumber ann ha).spectral_event S (Iio 1)
    measurableSet_Iio n S.vac
  rcases eq_or_ne n 0 with rfl | hn
  · filter_upwards [h] with k hk
    simpa [relativeEntry_countBandNumber] using hk
  filter_upwards [h, vacuum_positive (S.fock 1) hn] with k hk h₀
  change S.wave n S.vac k = 0 at h₀
  rw [hk, h₀, ite_self]

theorem projected_vacuum {H : Hilbert} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) S.vac = 0 := by
  have h := (wickVertexDyadic_projectedShell_annulusVacuum C c R ρ hs hℓ I hI
    S cap F hF hCap D wE wSq U hU).1
  simpa only [ContinuousLinearMap.comp_apply, band_vacuum,
    zero_apply] using DFunLike.congr_fun h S.vac

end QG.Scalar.Integration.RegisteredSplitting
