import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSpatialRelabel

/-! The labelled physical annular restriction keeps Bose symmetry under
any permutation of the active legs. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering
open ScalarModel
open private ae_trialAnnularAppend trialAnnularInput_ae_all
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput
open private trialBlockPerm trialBlockPerm_append
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension

theorem trialLegSet_perm_iff {V : Set Space3} {p : ℕ} (σ : Equiv.Perm (Fin p)) (k : Shell p) :
    k ∘ σ ∈ trialLegSet V p ↔ k ∈ trialLegSet V p := by
  change (∀ i, k (σ i) ∈ V) ↔ ∀ i, k i ∈ V
  exact (σ.surjective.forall (p := fun i => k i ∈ V)).symm

theorem trialShellPerm_annulus_preserving {V : Set Space3} (hV : MeasurableSet V)
    {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    MeasurePreserving (trialShellPerm σ) (volume.restrict (trialLegSet V p))
      (volume.restrict (trialLegSet V p)) := by
  have he : (trialShellPerm σ) ⁻¹' trialLegSet V p = trialLegSet V p := by
    ext k
    change trialShellPerm σ k ∈ trialLegSet V p ↔ k ∈ trialLegSet V p
    rw [show trialShellPerm σ k = k ∘ σ from funext (trialShellPerm_apply σ k)]
    exact trialLegSet_perm_iff σ k
  simpa only [he] using
    (trialShellPerm_measurePreserving σ).restrict_preimage (trialLegSet_measurable hV p)

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {V : Set Space3} (hV : MeasurableSet V)
variable (p q : ℕ)

theorem trialAnnularFockLabelledInput_bose (σ : Equiv.Perm (Fin p)) (v : H.E) :
    ∀ᵐ z ∂trialAnnularMeasure V p q, ∀ d : Spins p × Spins q,
      trialAnnularFockLabelledInput F hV p q v (z.1 ∘ σ,z.2) (d.1 ∘ σ,d.2) =
        trialAnnularFockLabelledInput F hV p q v z d := by
  let σ₀ := trialBlockPerm σ (Equiv.refl (Fin q))
  let e := (trialShellPerm σ).prodCongr (MeasurableEquiv.refl (Shell q))
  have hp : MeasurePreserving e (trialAnnularMeasure V p q) (trialAnnularMeasure V p q) :=
    (trialShellPerm_annulus_preserving hV σ).prod (MeasurePreserving.id _)
  have hb := ae_trialAnnularAppend hV p q ((F.valid (p+q) v).2.1 σ₀)
  simp only [trialAnnularFockLabelledInput_apply]
  have hu := trialAnnularInput_ae_all (V := V) F p q v
  filter_upwards [hp.quasiMeasurePreserving.ae hu, hu, hb] with z h₁ h₂ h₃ d
  have he (u : Shell p × Shell q) : e u = (u.1 ∘ σ,u.2) := by
    change (trialShellPerm σ u.1,u.2) = (u.1 ∘ σ,u.2)
    rw [show trialShellPerm σ u.1 = u.1 ∘ σ from funext (trialShellPerm_apply σ u.1)]
  rw [he z] at h₁
  rw [h₁, h₂]
  unfold trialAnnularRestrict
  congr 1
  have hs (α : Type) (u : Fin p → α) (w : Fin q → α) :
      Fin.append (u ∘ σ) w = Fin.append u w ∘ σ₀ := by
    simpa only [σ₀, Function.comp_def, Equiv.refl_apply] using
      (trialBlockPerm_append σ (Equiv.refl (Fin q)) u w).symm
  rw [hs Space3, hs Component]
  exact h₃ (Fin.append d.1 d.2)

end QG.Scalar.Scattering
