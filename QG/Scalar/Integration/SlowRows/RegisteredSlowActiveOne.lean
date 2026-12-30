import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockColumn
import QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
import Mathlib.Logic.Equiv.Fintype

/-! Annular cuts on ordered marked legs and permutation invariance of their masses. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields
open private lp_norm_sq_integral from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private permModes permModes_apply permModes_preserving from QG.Boson.Removal

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The momenta of every marked leg belong to the same annulus. -/
def slowActiveEvent {d n : ℕ} (ann : Set Space3) (e : Fin d ↪ Fin n) : Set (Modes n) :=
  {p | ∀ i, p.1 (e i) ∈ ann}

theorem slowActiveEvent_measurable {d n : ℕ} {ann : Set Space3}
    (ha : MeasurableSet ann) (e : Fin d ↪ Fin n) :
    MeasurableSet (slowActiveEvent ann e) := by
  rw [show slowActiveEvent ann e = ⋂ i : Fin d, {p : Modes n | p.1 (e i) ∈ ann} by
    ext p
    simp [slowActiveEvent]]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply (e i)).comp measurable_fst ha

/-- The sector mass density restricted to the marked annular legs. -/
def slowActiveSectorMass {d n : ℕ} (ann : Set Space3) (e : Fin d ↪ Fin n)
    (w : Sector n) : Modes n → ℝ :=
  (slowActiveEvent ann e).indicator (fun p => ‖w p.1 p.2‖^2)

theorem slowActiveSectorMass_integrable {d n : ℕ} {ann : Set Space3}
    (ha : MeasurableSet ann) (e : Fin d ↪ Fin n) {w : Sector n} (hw : SymmetricSector w) :
    Integrable (slowActiveSectorMass ann e w) (dm n) :=
  ((sector_memLp hw).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).indicator
    (slowActiveEvent_measurable ha e)

theorem slow_active_cut_integral {d n : ℕ} {H : Hilbert} {h : ℝ} (F : Fock H h)
    {ann : Set Space3} (ha : MeasurableSet ann) (e : Fin d ↪ Fin n) (u : H.E) :
    ‖hardModeCut (slowActiveEvent_measurable ha e) (hardFockColumn F n u)‖^2 =
      ∫ p, slowActiveSectorMass ann e (F.wave n u) p ∂dm n := by
  rw [lp_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hardModeCut_ae (slowActiveEvent_measurable ha e) (hardFockColumn F n u),
    hardFockColumn_ae F n u] with p hp hw
  rw [hp]
  by_cases hA : p ∈ slowActiveEvent ann e
  · rw [slowActiveSectorMass, indicator_of_mem hA, indicator_of_mem hA, hw]
  · simp [slowActiveSectorMass, indicator_of_notMem hA]

theorem slow_active_integrals_eq {d n : ℕ} (ann : Set Space3)
    (e f : Fin d ↪ Fin n) {w : Sector n} (hw : SymmetricSector w) :
    (∫ p, slowActiveSectorMass ann e w p ∂dm n) =
      ∫ p, slowActiveSectorMass ann f w p ∂dm n := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  rw [← (permModes_preserving σ).integral_comp']
  apply integral_congr_ae
  have hSymm : ∀ᵐ p : Modes n ∂dm n, ∀ a, w (p.1 ∘ σ) (a ∘ σ) = w p.1 a :=
    Measure.quasiMeasurePreserving_fst.ae (hw.2.1 σ)
  filter_upwards [hSymm] with p hp
  have hA : permModes σ p ∈ slowActiveEvent ann e ↔ p ∈ slowActiveEvent ann f := by
    simp only [slowActiveEvent, mem_ofPred_eq, permModes_apply, Function.comp_apply, hσ]
  change slowActiveSectorMass ann e w (permModes σ p) = slowActiveSectorMass ann f w p
  rw [slowActiveSectorMass, slowActiveSectorMass]
  by_cases hF : p ∈ slowActiveEvent ann f
  · rw [indicator_of_mem (hA.mpr hF), indicator_of_mem hF, permModes_apply]
    exact congrArg (fun z : ℂ => ‖z‖^2) (hp p.2)
  · rw [indicator_of_notMem (mt hA.mp hF), indicator_of_notMem hF]

end QG.Scalar.Integration.RegisteredSplitting
