import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPair
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPlane
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearRiesz
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearSymbol

/-! The installed Newton shear in the second weighted energy coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Evaporation.TerminalActualShearJets
open private weight_shiftAmp from QG.Boson.Removal.Spin
open private trialEinsteinStrongSymbol from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem shear_weight_shift (c : Constants) {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (xWeight 2 (toEnergy c f))) :
    frameRep (shift (xWeight 2 (toEnergy c f))) =ᵐ[volume]
      weightAmp (newtonShearWeight c) (frameRep (shift f)) := by
  have hWeight : xWeight 2 (toEnergy c f) = weightAmp (newtonShearWeight c) f := by
    funext k
    simp only [xWeight, toEnergy, weightedAmp, weightAmp, newtonShearWeight, Complex.coe_smul,
      mul_smul]
  have hEven (k : Space3) : newtonShearWeight c (-k) = newtonShearWeight c k := by
    simp only [newtonShearWeight, bracket, norm_neg]
  rw [hWeight] at hw ⊢
  filter_upwards [shift_rep hf, shift_rep hw] with k hk hkw
  change frameRep (shift (weightAmp (newtonShearWeight c) f)) k =
    (newtonShearWeight c k : ℂ) • frameRep (shift f) k
  rw [hk, hkw]
  exact (congrFun (weight_shiftAmp (newtonShearWeight c) hEven f) k).symm

/-- Testing the scaled installed shear against an annular amplitude
identifies it with the weighted Riesz shear in energy coordinates. -/
theorem newton_shear_lift {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    {f g : Amp} (hf : Amplitude f) (hx : X 2 (toEnergy c f)) (hg : Annular g) :
    let U := dilationFrame hL
    let u := U (shift f)
    let v := shift (xWeight 2 (toEnergy c f))
    (3 / c.hbar) * (L * A.A u u (U (shift (xWeight 2 (toEnergy c g))))) =
      ⟪newtonShearRiesz c A.cut L v v, shift g⟫_ℝ := by
  intro U u v
  let w := shift (xWeight 2 (toEnergy c g))
  have hInput := shear_weight_shift c hf hx
  have hTest := shear_weight_shift c hg.1 (newton_shear_annular_energy c hg)
  have hIntegral (a : Spins 3) :
      (∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => (A.cut.weight (L⁻¹ • k) : ℂ) * uncutWhiteSymbol c k a)
        (frameRep (shift f)) (frameRep (shift f)) (frameRep w) p) =
      (↑(c.hbar / (2 * Real.sqrt 2)) : ℂ) * ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => (A.cut.weight (L⁻¹ • k) : ℂ) * trialEinsteinStrongSymbol c k a)
        (frameRep v) (frameRep v) (frameRep (shift g)) p := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [newton_shear_symbol c, (plane_leg_quasiMeasurePreserving 0).ae hInput,
      (plane_leg_quasiMeasurePreserving 1).ae hInput,
      (plane_leg_quasiMeasurePreserving 2).ae hTest] with p hSymbol h₀ h₁ h₂
    let k := planeTriple p
    change frameRep v p.1 = weightAmp (newtonShearWeight c) (frameRep (shift f)) p.1 at h₀
    change frameRep v p.2 = weightAmp (newtonShearWeight c) (frameRep (shift f)) p.2 at h₁
    change frameRep w (-p.1 - p.2) =
      weightAmp (newtonShearWeight c) (frameRep (shift g)) (-p.1 - p.2) at h₂
    simp only [spinTriple, h₀, h₁, h₂, weightAmp, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (A.cut.weight (L⁻¹ • k) : ℂ) *
          (uncutWhiteSymbol c k a * (newtonShearWeight c (k 2) : ℂ)) *
          frameRep (shift f) (k 0) (a 0) * frameRep (shift f) (k 1) (a 1) *
          frameRep (shift g) (k 2) (a 2) := by ac_rfl
      _ = _ := by rw [hSymbol a]; ac_rfl
  change (3 / c.hbar) * (L * A.A (dilationFrame hL (shift f)) (dilationFrame hL (shift f))
    (dilationFrame hL w)) = ⟪newtonShearRiesz c A.cut L v v, shift g⟫_ℝ
  rw [newton_shear_plane A hL, newton_shear_riesz_inner]
  simp_rw [hIntegral]
  rw [← Finset.mul_sum, Complex.re_ofReal_mul, ← mul_assoc, ← mul_div_assoc,
    div_mul_cancel₀ _ c.quantum.ne']

end QG.Scalar.Laboratory
