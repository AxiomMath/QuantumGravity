import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCovariance
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationEvents

/-! Spatial rotations of finite-mode polynomials on radial momentum bands. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields QG.Scalar.Binding
open BindingSourceRotation (transformAmp_rest)
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

set_option autoImplicit false

/-- Total number commutes with the physical rotations, scalar sign and mate. -/
theorem newtonHitQ_symmetries (n : ℕ) :
    (∀ g v, wickVertexDyadic_physicalRotation completedSectors g (newtonHitQ n v) =
      newtonHitQ n (wickVertexDyadic_physicalRotation completedSectors g v)) ∧
    (∀ v, completedSectors.sign (newtonHitQ n v) = newtonHitQ n (completedSectors.sign v)) ∧
    (∀ v, completedSectors.mate (newtonHitQ n v) = newtonHitQ n (completedSectors.mate v)) := by
  obtain ⟨hR, _, hS, hM⟩ := wickVertexDyadic_radialEvent_commutes completedSectors
    ShellObservable.number (measurableSet_Iic (a := (n : ℝ))) (fun _ _ _ _ => Iff.rfl)
  exact ⟨fun g v => (hR g v).symm, fun v => (hS v).symm, fun v => (hM v).symm⟩

/-- The physical rotation preserves finite-mode approximations on every
count square when the momentum band is radial. -/
theorem newton_hit_rotation_action (V : Set Space3)
    (hV : ∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ V ↔ q ∈ V)) (g : Rotation) :
    NewtonHitAction V
      (wickVertexDyadic_physicalRotation completedSectors g).conjStarAlgEquiv.toStarRingEquiv := by
  let A := wickVertexDyadic_restFrame g
  have hA : A.L (1, 0) = (1, 0) := wickVertexDyadic_restFrame_fixes_time g 1
  let R := (vacancyLorentzRotation A hA).val
  refine NewtonHitAction.of_coherent_unitary (wickVertexDyadic_physicalRotation completedSectors g)
    (fun n => (newtonHitQ_symmetries n).1 g) (transform_valid A)
    (fun {f} hf => completedSectors.helicity A f hf) (transform_pair A) ?_
  intro f hf hs
  let hPres := R.symm.measurePreserving.quasiMeasurePreserving
  filter_upwards [hPres.ae hs, hPres.ae hf.2, ae_momentum_ne_zero] with k hks hkScreen hk hOut
  have hZero : f (R.symm k) = 0 :=
    hks (fun h => hOut ((hV _ _ (R.symm.norm_map k)).mp h))
  funext a
  rw [transformAmp_rest A hA f hk hkScreen a, hZero]
  simp

end QG.Scalar.Laboratory
