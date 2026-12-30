import QG.Scalar.Fields.Transfers.MovingOrderedWaitFrequencySplit
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularLabelledBose

/-! Separate the hard legs from the inactive soft legs within each
complementary occupation without changing the Cartesian measure. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private ae_trialAnnularAppend trialAnnularInput_ae_all
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput
open private trialBlockPerm trialBlockPerm_append
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension

private theorem trialLegSet_append_preimage (A : Set Space3) (p q : ℕ) :
    trialAnnularAppend p q ⁻¹' trialLegSet A (p+q) = trialLegSet A p ×ˢ trialLegSet A q := by
  ext z
  change (∀ k, trialAnnularAppend p q z k ∈ A) ↔
    (∀ k, z.1 k ∈ A) ∧ (∀ k, z.2 k ∈ A)
  rw [trialAnnularAppend_apply]
  constructor
  · intro h
    exact ⟨fun k => by simpa only [Fin.append_left] using h (k.castAdd q),
      fun k => by simpa only [Fin.append_right] using h (k.natAdd p)⟩
  · rintro ⟨h₁,h₂⟩
    apply Fin.addCases
    · simpa only [Fin.append_left] using h₁
    · simpa only [Fin.append_right] using h₂

private theorem trialLegSet_inter (A B : Set Space3) (n : ℕ) :
    trialLegSet A n ∩ trialLegSet B n = trialLegSet (A ∩ B) n := by
  ext z
  exact forall_and.symm

/-- The complement of the active soft annulus has a Cartesian hard list
and an inactive soft list. When the active annulus lies on the soft
side, the hard list keeps its original measure. -/
theorem movingOrderedWait_collisionComplement_measure {V : Set Space3}
    (hV : MeasurableSet V) (h r : ℝ) (hSoft : V ⊆ movingOrderedWait_softBand h r)
    (b d : ℕ) :
    let W := movingOrderedWait_softBand h r
    MeasurePreserving (trialAnnularAppend b d)
      ((volume.restrict (trialLegSet Wᶜ b)).prod (volume.restrict (trialLegSet (W \ V) d)))
      (volume.restrict (trialLegSet Vᶜ (b+d) ∩ trialActivePattern Wᶜ (trialAnnularPattern b d))) := by
  intro W
  have hW : MeasurableSet W := movingOrderedWait_softBand_measurable h r
  have hA : MeasurableSet (trialLegSet Vᶜ (b+d)) := trialLegSet_measurable hV.compl (b+d)
  have h := (trialAnnularAppend_measurePreserving hW.compl b d).restrict_preimage hA
  rw [trialLegSet_append_preimage, Measure.prod_restrict,
    Measure.restrict_restrict hA] at h
  have h₁ : trialLegSet Vᶜ b ∩ trialLegSet Wᶜ b = trialLegSet Wᶜ b :=
    inter_eq_right.mpr fun _ hb k => fun hv => hb k (hSoft hv)
  have h₂ : trialLegSet Vᶜ d ∩ trialLegSet (Wᶜ)ᶜ d = trialLegSet (W \ V) d := by
    rw [trialLegSet_inter, compl_compl, inter_comm]
    rfl
  rw [Measure.restrict_restrict ((trialLegSet_measurable hV.compl b).prod
    (trialLegSet_measurable hV.compl d)), prod_inter_prod, h₁, h₂, ← Measure.prod_restrict] at h
  exact h

/-- The annular labelled column is Bose symmetric in its complement
coordinates as well as in the active coordinates. -/
theorem movingOrderedWait_collisionComplement_bose {H : Hilbert} {hbar : ℝ}
    (F : Fock H hbar) {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ)
    (σ : Equiv.Perm (Fin q)) (v : H.E) :
    ∀ᵐ z ∂trialAnnularMeasure V p q, ∀ d : Spins p × Spins q,
      trialAnnularFockLabelledInput F hV p q v (z.1,z.2 ∘ σ) (d.1,d.2 ∘ σ) =
        trialAnnularFockLabelledInput F hV p q v z d := by
  let σ₀ := trialBlockPerm (Equiv.refl (Fin p)) σ
  let e := (MeasurableEquiv.refl (Shell p)).prodCongr (trialShellPerm σ)
  have hp : MeasurePreserving e (trialAnnularMeasure V p q) (trialAnnularMeasure V p q) :=
    (MeasurePreserving.id _).prod (trialShellPerm_annulus_preserving hV.compl σ)
  have hb := ae_trialAnnularAppend hV p q ((F.valid (p+q) v).2.1 σ₀)
  simp only [trialAnnularFockLabelledInput_apply]
  have hu := trialAnnularInput_ae_all (V := V) F p q v
  filter_upwards [hp.quasiMeasurePreserving.ae hu, hu, hb] with z h₁ h₂ h₃ s
  have he : e z = (z.1,z.2 ∘ σ) := by
    change (z.1,trialShellPerm σ z.2) = (z.1,z.2 ∘ σ)
    rw [show trialShellPerm σ z.2 = z.2 ∘ σ from funext (trialShellPerm_apply σ z.2)]
  rw [he] at h₁
  rw [h₁, h₂]
  unfold trialAnnularRestrict
  congr 1
  have hs (α : Type) (x : Fin p → α) (y : Fin q → α) :
      Fin.append x (y ∘ σ) = Fin.append x y ∘ σ₀ := by
    simpa only [σ₀, Function.comp_def, Equiv.refl_apply] using
      (trialBlockPerm_append (Equiv.refl (Fin p)) σ x y).symm
  rw [hs Space3, hs Component]
  exact h₃ (Fin.append s.1 s.2)

end QG.Scalar.Fields
