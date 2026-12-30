import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelSeparation
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedLabel
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Geometry.Normalization.Vacuum

/-! Identify the signed row velocity on the physical amplitude from its slopes. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open QG.Scalar.Geometry (toEnergy_X_two)
open QG.Scalar.Geometry.DifferenceProof (amplitudeSum pairSumLeft)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem signed_label_to_energy (c : Constants) (g : Amp) :
    toEnergy c (newtonSignedLabel c g) = -c.hbar • vectorField g := by
  have hTransfer : toEnergy c (newtonSignedLabel c g) = newtonSignedLabel c (toEnergy c g) := by
    funext k
    exact smul_comm (Real.sqrt (c.hbar * ‖k‖)) Complex.I (toEnergy c g k)
  rw [hTransfer, newton_signed_label_free]
  funext k i
  simp only [QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel, QG.Scalar.Integration.freeEnergyFrequency, weightAmp, vectorField,
    Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

private theorem signed_label_velocity (c : Constants) (L : ℝ) (g : Amp) :
    (-(L / c.hbar)) • newtonSignedLabel c g =ᵐ[volume] L • toAmp c (vectorField g) := by
  have he := toAmp_toEnergy c (newtonSignedLabel c g)
  rw [signed_label_to_energy] at he
  filter_upwards [he] with k hk
  have hk' : -c.hbar • toAmp c (vectorField g) k = newtonSignedLabel c g k := by
    exact (smul_comm (-c.hbar) (Real.sqrt (c.hbar * ‖k‖))⁻¹ (vectorField g k)).trans hk
  change (-(L / c.hbar)) • newtonSignedLabel c g k = L • toAmp c (vectorField g) k
  rw [← hk', smul_smul, show -(L / c.hbar) * -c.hbar = L by field_simp [c.quantum.ne']]

/-- The real energy slope and the signed row label slopes on all Schwartz
labels determine the actual displacement velocity almost everywhere. -/
theorem newton_signed_generator (c : Constants) {f g : Amp} {L : ℝ} {I : Finset ℕ}
    {D : ℕ → Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f)) (hg : X 2 g)
    (hD : ∀ i ∈ I, Amplitude (D i))
    (hslope : ∀ z : Label, let h := amplitude c.hbar z
      2 * (pairAmp g (toEnergy c h)).re = 2 * (pairAmp (toEnergy c f) (toEnergy c h)).re +
        ∑ i ∈ I, -2 * (pairAmp (D i) h).im) :
    newtonSignedVelocity c f L I D =ᵐ[volume] L • toAmp c (vectorField g) := by
  let free := QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel c.hbar f
  have hFree : Amplitude free := by
    rw [show free = newtonSignedLabel c (toEnergy c f) from (newton_signed_label_free c f).symm]
    apply amplitude_smul
    refine ⟨(toEnergy_X_two c hy).1.1, ?_⟩
    filter_upwards [hf.2] with k hk
    let q := Real.sqrt (c.hbar * ‖k‖)
    simpa only [q, toEnergy, weightedAmp, Complex.coe_smul] using
      screen_smul (q : ℂ) (screen_smul (q : ℂ) hk)
  have hSum : Amplitude (∑ i ∈ I, D i) := amplitudeSum I hD
  have hLabel : Amplitude (newtonSignedLabel c g) := amplitude_smul _ (toEnergy_X_two c hg).1
  have hIdent : free + ∑ i ∈ I, D i =ᵐ[volume] newtonSignedLabel c g := by
    apply newton_label_separation c.quantum (amplitude_add hFree hSum) hLabel
    intro z
    let h := amplitude c.hbar z
    have hh : Amplitude h := amplitude_valid c.quantum z
    have hSlope := hslope z
    change 2 * (pairAmp g (toEnergy c h)).re =
      2 * (pairAmp (toEnergy c f) (toEnergy c h)).re + ∑ i ∈ I, -2 * (pairAmp (D i) h).im at hSlope
    rw [← newton_signed_label_pair c g h, ← newton_signed_label_pair c (toEnergy c f) h,
      newton_signed_label_free, ← Finset.mul_sum] at hSlope
    change (pairAmp (free + ∑ i ∈ I, D i) h).im = _
    rw [pair_add_left hFree hSum hh, pairSumLeft I hD hh, Complex.add_im, Complex.im_sum]
    linarith only [hSlope]
  exact (hIdent.const_smul (-(L / c.hbar))).trans (signed_label_velocity c L g)

end QG.Scalar.Laboratory
