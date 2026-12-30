import QG.Scalar.Fields.Newton.Profiles.NewtonColourMask
import QG.Scalar.Fields.Occupation.GuardDiagonals

/-! Apply a real contraction on each sector of the registered Fock space. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical Recognition Spectral
open Scattering.RadialRegistration (base)
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem event_motion (c : Constants) (D : ShellObservable ℝ)
    (hi : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n k, D.value n (R ∘ k) = D.value n k)
    (M : RadialMotion) (U : Set ℝ) (hU : MeasurableSet U) :
    Function.Commute ((D.spectral completedSectors).P U) (M.act (base c)) := by
  let A (n : ℕ) := D.value n ⁻¹' U
  have hMeas (n : ℕ) : MeasurableSet (A n) := D.measurable n hU
  have hPerm (n : ℕ) (π : Equiv.Perm (Fin n)) (k : Shell n) : k ∘ π ∈ A n ↔ k ∈ A n := by
    simp only [A, mem_preimage, D.perm]
  have hProjection :
      (D.spectral completedSectors).P U = CellRegion.shellSetProjection (base c) A hMeas hPerm := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [D.spectral_event completedSectors U hU n v,
      CellRegion.shellSetProjection_wave (base c) A hMeas hPerm n v] with k hD hShell
    exact hD.trans hShell.symm
  rw [hProjection]
  refine M.op_commute (shellMask_spatiallyEquivariant (base c) A hMeas hPerm ?_)
  intro R n k
  simp only [A, mem_preimage, hi]

/-- One radial shell mask with its exact sector action, including the
antiunitary symmetry and every clipped half-count. -/
theorem newton_colour_multiplier (c : Constants) (D : ShellObservable ℝ)
    (hD : ∀ n k, |D.value n k| ≤ 1)
    (hi : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n k, D.value n (R ∘ k) = D.value n k) :
    ∃ P : Op completedHilbert, NewtonColourMask c P ∧
      ∀ n (v : completedHilbert.E), ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        (D.value n k : ℂ) • completedSectors.wave n v k := by
  let f (x : ℝ) := max (-1) (min x 1)
  let A := D.spectral completedSectors
  let P := A.bounded (fun x => (f x : ℂ))
  have hb (x : ℝ) : ‖(f x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hf : IsBoundedBorel (fun x => (f x : ℂ)) :=
    ⟨(measurable_const.max (measurable_id.min measurable_const)).complex_ofReal, 1, hb⟩
  have hE {U : Set ℝ} (hU : MeasurableSet U) : Commute P ((base c).F.energy.P U) := by
    refine (bounded_commutes_of_events A _ (fun V hV => ?_) hf).symm
    exact shell_commute completedSectors (ShellObservable.charge c.hbar) D
      (measurable_fst hU) hV
  refine ⟨P, ⟨?_,?_,?_,hE,?_,?_⟩, ?_⟩
  · change (A.bounded (fun x => (f x : ℂ))).adjoint = A.bounded (fun x => (f x : ℂ))
    rw [boundedAdj A hf]
    congr 1
    funext x
    exact Complex.conj_ofReal _
  · intro v
    simpa only [one_mul] using P.le_of_opNorm_le (boundedNorm A hf zero_le_one hb) v
  · intro U hU
    exact (bounded_commutes_of_events A _ (fun _ hV =>
      shell_commute completedSectors ShellObservable.number D hU hV) hf).symm
  · intro s ℓ _ _ L
    let N := relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
      (wickVertexDyadic_annulus_measurable _ _)
    exact (wickVertexDyadic_shellMultipliers_commute completedSectors D N hf
      (wickVertexDyadic_annularWeightSymbol_borel (L / (c.hbar / (24*s*ℓ))))).mul_right
        (hE measurableSet_Iic)
  · intro M
    rw [← funext (M.realAction_apply (base c))]
    refine FittedRoundedSymmetry.bounded_real_commutes (M.realAction (base c)) A ?_ hf
    intro U hU
    rw [funext (M.realAction_apply (base c))]
    exact event_motion c D hi M U hU
  · intro n v
    filter_upwards [D.spectral_bounded completedSectors hf n v] with k hk
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hD n k)
    exact hk.trans (by rw [show f (D.value n k) = D.value n k from
      by unfold f; rw [min_eq_left h₂, max_eq_right h₁]])

end QG.Scalar.Fields
