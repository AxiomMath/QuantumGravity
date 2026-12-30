import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCovariance
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Boson.JointFlight

/-! The additive free phases act on finite-mode polynomials in each band. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open private countSpectralPhase from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open private countDiagonal_commute from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage
open private sharpMomentumPhase_pair sharpMomentumPhase_wave
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
open private energy_bounded_wave from QG.Boson.JointFlight

set_option autoImplicit false

private theorem hitPhase_additive_action (V : Set Space3) (A : Spectrum completedHilbert)
    (t : ℝ) {w : Space3 → ℝ} (hw : Measurable w)
    (hWave : ∀ s n v, ∀ᵐ k ∂volume,
      completedSectors.wave n (A.bounded (wave s) v) k =
        wave s (∑ j, w (k j)) • completedSectors.wave n v k) :
    NewtonHitAction V (countSpectralPhase A t).conjStarAlgEquiv.toStarRingEquiv := by
  let S := completedSectors
  let U := countSpectralPhase A t
  have hQ (n : ℕ) (v : completedHilbert.E) : U (newtonHitQ n v) = newtonHitQ n (U v) :=
    (countDiagonal_commute S ShellObservable.number
      (d := Iic (n : ℝ)) measurableSet_Iic hWave t v).symm
  have hExp {f : Amp} (hf : Amplitude f) : U (S.expVec f) =
      S.expVec (sharpMomentumPhase w t f) := by
    rw [← sharpMomentumPhase_wave S hw t hf]
    apply S.ext
    intro n
    filter_upwards [hWave t n (S.expVec f),
      (sharpAdditiveObservable w hw).spectral_bounded S (waveBB t) n (S.expVec f)]
      with k hA hB
    exact hA.trans hB.symm
  refine NewtonHitAction.of_coherent_unitary U hQ (sharpMomentumPhase_valid hw t)
    (fun hf => hExp hf) (fun {f g} _ _ => sharpMomentumPhase_pair w t f g) ?_
  intro f _ hf
  filter_upwards [hf] with k hk h
  simp only [sharpMomentumPhase, hk h, smul_zero]

/-- Both physical additive energy phases preserve finite-mode approximations
on every count square for any subset of momentum space. -/
theorem newton_hit_phase_action (V : Set Space3) (hbar t : ℝ) (A : Spectrum completedHilbert)
    (hA : A = (completedSectors.fock hbar).energy ∨
      A = (relativeEntry_countSquareEnergy hbar).spectral completedSectors) :
    let U := countSpectralPhase A t
    NewtonHitAction V U.conjStarAlgEquiv.toStarRingEquiv := by
  dsimp only
  rcases hA with rfl | rfl
  · refine hitPhase_additive_action V _ t (w := fun k => hbar * ‖k‖)
      (measurable_const.mul continuous_norm.measurable) ?_
    intro s n v
    simpa only [freeTotal_time] using
      (energy_bounded_wave completedSectors (h := hbar) (waveBB s) n v)
  · refine hitPhase_additive_action V _ t (w := fun k => (hbar * ‖k‖) ^ 2)
      ((measurable_const.mul continuous_norm.measurable).pow_const 2) ?_
    exact fun s n v =>
      (relativeEntry_countSquareEnergy hbar).spectral_bounded completedSectors (waveBB s) n v

end QG.Scalar.Laboratory
