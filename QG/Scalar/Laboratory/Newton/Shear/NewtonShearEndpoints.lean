import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPhysical
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearReverse
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearAccuracy
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearUndo

/-! Entry and exit of the same physical shear. The high norm and
ordinary amplitude at exit have uniform bounds before fixing the
terminal accuracy. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open QG.Scalar.Geometry (lower_X xNorm_eq_of_ae xNorm_zero)

set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- The physical start stays in a fixed weighted label ball, and
enters every order-two neighbourhood of the uncut sheared datum. -/
theorem newton_shear_start {c : Constants} (A : Shear c) (z : Label) :
    ∃ R > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      let f := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
      Amplitude f ∧ (∀ j, Amplitude (weightAmp (labelWeight j) f)) ∧
      normAmp (weightAmp (labelWeight 70) f) ≤ R ∧ X 2 (toEnergy c f) ∧
      xNorm 2 (toEnergy c f - newtonStrongCentre c (energyData c z)) ≤ ε := by
  let g := amplitude c.hbar z
  have hg := amplitude_valid c.quantum z
  have hw (j : ℕ) := weighted_amplitude_valid j c.quantum z
  obtain ⟨K,hK,hPrice⟩ := newtonFittedCenter_weighted A 70
  let R := normAmp (weightAmp (labelWeight 70) g) +
    K * normAmp (weightAmp (labelWeight 72) g)^2
  have hR : 0 ≤ R := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hK (sq_nonneg _))
  refine ⟨R+1,by positivity,?_⟩
  intro ε hε
  have hx := Canonical.CarrierLabels.smoothLabels c z 2
  obtain ⟨δ,hδ,stable⟩ := newton_shear_stable c A.cut hx hε
  have close : xNorm 2 (energyData c z - energyData c z) ≤ δ := by
    rw [sub_self,xNorm_zero]
    exact hδ.le
  filter_upwards [stable] with L atL hL f
  obtain ⟨hf,_,hfW,_⟩ := newtonFittedCenter_amplitudes A hL hg hw
  obtain ⟨_,hX,eq⟩ := newton_shear_physical A hL hg hw
  refine ⟨hf,hfW,(hPrice hL hg (hw 70) (hw 72)).2.trans
    (le_add_of_nonneg_right zero_le_one),hX,?_⟩
  exact (xNorm_eq_of_ae 2 (eq.sub EventuallyEq.rfl)).trans_le (atL hx close)

/-- Undo the actual shear on the terminal label. The order-two
neighbourhood is around the forward uncut shear, and order six
is measured against the original unsheared target. -/
theorem newton_shear_finish {c : Constants} (A : Shear c)
    {target : Amp} (ht : X 67 target) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B ≥ (0:ℝ), ∀ η > (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ (hL : 0 < L) {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 70) f) ≤ R →
      xNorm 2 (toEnergy c f - newtonStrongCentre c target) ≤ ε →
      ∃ Y : Amp, X 67 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y-target) ≤ η ∧
        xNorm 67 Y ≤ B ∧ normAmp (toAmp c Y) ≤ B ∧
        responseLargeKickCenterLabel A hL (toAmp c Y) =ᵐ[volume] f := by
  obtain ⟨B,hB,undo⟩ := newton_shear_undo A hR
  refine ⟨B,hB,?_⟩
  intro η hη
  obtain ⟨δ,hδ,accuracy⟩ := newton_shear_accuracy c ht hB hη
  obtain ⟨ε,hε,stable⟩ := newton_shear_reverse c A.cut (lower_X (by decide : 2 ≤ 67) ht).1 hδ
  refine ⟨ε,hε,?_⟩
  filter_upwards [stable] with L atL hL f hf hw hN hNear
  let u := -responseLargeKickCenterLabel A hL (-f)
  let Y := toEnergy c u
  obtain ⟨hY,hAmp,h67,hSize,hEq,hRecover⟩ := undo hL hf hw hN
  refine ⟨Y,hY,hAmp,accuracy hY h67 ?_,h67,hSize,hRecover⟩
  have hw' (j : ℕ) : Amplitude (weightAmp (labelWeight j) (-f)) := by
    have eq : weightAmp (labelWeight j) (-f) = -weightAmp (labelWeight j) f := by
      funext k
      simp only [weightAmp, Pi.neg_apply, smul_neg]
    exact eq.symm ▸ amplitude_neg (hw j)
  have hPhys := (newton_shear_physical A hL (amplitude_neg hf) hw').2.2
  have hNeg (g : Amp) : toEnergy c (-g) = -toEnergy c g := by
    funext k
    simp only [toEnergy, weightedAmp, Pi.neg_apply, smul_neg]
  rw [hNeg] at hPhys
  change toAmp c Y =ᵐ[volume] u at hEq
  have hFinal : toEnergy c (toAmp c Y) =ᵐ[volume]
      -newtonMaskedCentre c A.cut L (-toEnergy c f) := by
    have he : toEnergy c (toAmp c Y) =ᵐ[volume] toEnergy c u :=
      hEq.mono fun k hk => by simp only [toEnergy, weightedAmp, hk]
    refine he.trans ?_
    rw [show u = -responseLargeKickCenterLabel A hL (-f) from rfl, hNeg]
    exact hPhys.neg
  exact (xNorm_eq_of_ae 2 (hFinal.sub EventuallyEq.rfl)).trans_le
    (atL (newton_energy_label c 2 hf (hw 3)).1 hNear)

end QG.Scalar.Laboratory
