import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCubicColumn
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledSlots
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds

/-! Compare the literal seven-leg scattering coefficient with the divided field row. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private spinDelta from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
open private trialPairEnergyWeights from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient

private theorem outsidePair_eq {j : ℕ} (c : Constants) (A : Index j) (r : ℝ)
    (b p q : Space3) (a d : Component) (hp : p ∈ annulus A) (hq : q ∈ annulus A) :
    (if a = d then conj (responseCalibrationOutsideColumn c r (radius A) (unitBand j) none b p) *
        responseCalibrationOutsideColumn c r (radius A) (unitBand j) none b q else 0) =
      ((r : ℂ)^2)⁻¹ * (fourierNormalization : ℂ)^2 *
        (cis ⟪b,q-p⟫_ℝ * spinDelta a d) *
        (min 1 (Real.sqrt ‖p‖)⁻¹ * min 1 (Real.sqrt ‖q‖)⁻¹ : ℝ) *
        (Real.sqrt (c.hbar * ‖p‖) * Real.sqrt (c.hbar * ‖q‖) : ℝ) := by
  by_cases ha : a = d
  · simp only [ite_eq_left ha, spinDelta, mul_one, installedOutsideColumn_eq, map_mul, Complex.conj_ofReal,
      einsteinOutsideWeight, ite_eq_left hp, ite_eq_left hq, Complex.ofReal_mul,
      div_eq_mul_inv, sub_eq_add_neg]
    rw [show conj (cis ⟪b,p⟫_ℝ) = cis (-⟪b,p⟫_ℝ) by simp [cis, ← Complex.exp_conj]]
    simp only [inner_add_right, inner_neg_right, cis_add_delay, Complex.ofReal_inv, ← inv_pow]
    ring
  · simp [ha, spinDelta]

private theorem localColumn_eq_zero {j : ℕ} (c : Constants) (A : Index j) (L r : ℝ)
    (pair : Bool) (b q : Space3) (d : Component) (hq : q ∉ annulus A) :
    responseCalibrationLocalColumn c (patch L) r (radius A) pair none b d q = 0 := by
  have h : ‖q‖ ∉ Ico (radius A) (2 * radius A) := hq
  funext p a
  simp [responseCalibrationLocalColumn, responseCalibrationIncident, h]

private theorem outsideColumn_eq_zero {j : ℕ} (c : Constants) (A : Index j) (r : ℝ)
    (b q : Space3) (hq : q ∉ annulus A) :
    responseCalibrationOutsideColumn c r (radius A) (unitBand j) none b q = 0 := by
  rw [installedOutsideColumn_eq, einsteinOutsideWeight, ite_eq_right hq]
  simp

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)
local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)

def installedPolarizedKernel : ResponseCalibrationPositionKernel (i+1) (o+1) :=
  responseCalibrationPolarizedPositionKernel c j (dyadicCut 0).rho step (patch L) r
    (radius B.1) (radius B.2.1) (unitBand j) (radius ∘ B.2.2)
    (responseCalibrationInstalledSlots ε) (fun _ => none)

private theorem installedMKernel_form (b : Space3) (u : Modes (o+2)) (v : Modes (i+2)) :
    let f (t : Fin 3) := responseCalibrationLocalColumn c (patch L) r (radius (B.2.2 t))
      false none b (trialSignedTail ε u.2 v.2 t) (trialSignedTail ε u.1 v.1 t)
    installedPolarizedKernel c B L r ε b (responseCalibrationInstalledOut ε u) (responseCalibrationInstalledIn ε v) =
      (if u.2 0 = v.2 0 then
          conj (responseCalibrationOutsideColumn c r (radius B.1) (unitBand j) none b (u.1 0)) *
            responseCalibrationOutsideColumn c r (radius B.1) (unitBand j) none b (v.1 0)
        else 0) *
      pairAmp (responseCalibrationLocalColumn c (patch L) r (radius B.2.1) true none b (u.2 1) (u.1 1))
        (responseCalibrationLocalColumn c (patch L) r (radius B.2.1) true none b (v.2 1) (v.1 1)) *
      responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ B.2.2)
        (responseCalibrationCommutingBranch (!ε 0) (f 0))
        (responseCalibrationCommutingBranch (!ε 1) (f 1))
        (responseCalibrationCommutingBranch (!ε 2) (f 2)) := by
  intro f
  unfold installedPolarizedKernel responseCalibrationPolarizedPositionKernel
  have h₀ := responseCalibration_installedSlots_cubic ε u v 0
  have h₁ := responseCalibration_installedSlots_cubic ε u v 1
  have h₂ := responseCalibration_installedSlots_cubic ε u v 2
  have hS₀ := responseCalibration_installedSlots_sign ε 0
  have hS₁ := responseCalibration_installedSlots_sign ε 1
  have hS₂ := responseCalibration_installedSlots_sign ε 2
  change responseCalibrationMiddleMode (responseCalibrationInstalledSlots ε) _ _ 2 = _ at h₀
  change responseCalibrationMiddleMode (responseCalibrationInstalledSlots ε) _ _ 3 = _ at h₁
  change responseCalibrationMiddleMode (responseCalibrationInstalledSlots ε) _ _ 4 = _ at h₂
  change responseCalibrationRowSigns (responseCalibrationInstalledSlots ε) (.inr 2) = _ at hS₀
  change responseCalibrationRowSigns (responseCalibrationInstalledSlots ε) (.inr 3) = _ at hS₁
  change responseCalibrationRowSigns (responseCalibrationInstalledSlots ε) (.inr 4) = _ at hS₂
  simp only [responseCalibration_installedSlots_pair_zero, responseCalibration_installedSlots_pair_one,
    h₀, h₁, h₂, hS₀, hS₁, hS₂]
  rfl

private theorem installedMKernel_zero (b : Space3) (u : Modes (o+2)) (v : Modes (i+2))
    (h : ¬ assigned B ε (u.1,v.1)) :
    installedPolarizedKernel c B L r ε b (responseCalibrationInstalledOut ε u) (responseCalibrationInstalledIn ε v) = 0 := by
  rw [installedMKernel_form]
  dsimp only
  simp only [assigned, not_and_or, not_forall] at h
  rcases h with hu | hv | hu | hv | ⟨t, ht⟩
  · simp [outsideColumn_eq_zero c B.1 r b _ hu]
  · simp [outsideColumn_eq_zero c B.1 r b _ hv]
  · simp [localColumn_eq_zero c B.2.1 L r true b _ _ hu, pairAmp]
  · simp [localColumn_eq_zero c B.2.1 L r true b _ _ hv, pairAmp]
  · have hzero (sgn : Bool) : responseCalibrationCommutingBranch sgn (0 : Amp) = 0 := by
      have hh := responseCalibration_commutingBranch_smul sgn 0 (0 : Amp)
      simpa only [zero_smul, map_zero, ite_self] using hh
    fin_cases t
    · change trialSignedTail ε u.1 v.1 0 ∉ annulus (B.2.2 0) at ht
      rw [localColumn_eq_zero c _ L r false b _ _ ht, hzero]
      simp [responseCalibrationCubicValue, spinTriple]
    · change trialSignedTail ε u.1 v.1 1 ∉ annulus (B.2.2 1) at ht
      rw [localColumn_eq_zero c _ L r false b _ _ ht, hzero]
      simp [responseCalibrationCubicValue, spinTriple]
    · change trialSignedTail ε u.1 v.1 2 ∉ annulus (B.2.2 2) at ht
      rw [localColumn_eq_zero c _ L r false b _ _ ht, hzero]
      simp [responseCalibrationCubicValue, spinTriple]

/-- For every occurrence in the installed scattering list the exact position coefficient,
including the seven divisors, equals the corresponding field branch times that occurrence's
real polarization weight. -/
theorem einsteinRawPositionKernel_eq_polarized
    (e : {e // e ∈ terms c B}) :
    ∃ w : ℝ, (w = 0 ∨ ∃ d : ℕ, w = (1/2 : ℝ)^d) ∧
      ∀ (b : Space3)
        (u : Modes (Fintype.card (TrialNegativeSlots e.val.1)+2))
        (v : Modes (Fintype.card (TrialPositiveSlots e.val.1)+2)),
        ((r : ℂ)^7)⁻¹ * einsteinRawPositionKernel B (L := L) e b u v =
          (w : ℂ) * installedPolarizedKernel c B L r e.val.1 b
            (responseCalibrationInstalledOut e.val.1 u) (responseCalibrationInstalledIn e.val.1 v) := by
  have hw : ∃ w : ℝ, (w = 0 ∨ ∃ d : ℕ, w = (1/2 : ℝ)^d) ∧
      e.val.2 = w • trialSignatureProject (List.finRange 3) e.val.1 ((assignedMask B.2.2).term c).form := by
    rcases installedSelectedSignature c B e with h | ⟨d, hd⟩
    · exact ⟨0, Or.inl rfl, h.trans (zero_smul ℝ (_ : TrialTaylorForm 3)).symm⟩
    · exact ⟨_, Or.inr ⟨d, rfl⟩, hd⟩
  obtain ⟨w, hw, hForm⟩ := hw
  refine ⟨w, hw, fun b u v => ?_⟩
  by_cases h : assigned B e.val.1 (u.1,v.1)
  · have hA := h
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hA
    rw [installedMKernel_form, outsidePair_eq c B.1 r b _ _ _ _ h₀ h₁,
      installedInnerPair_eq c B.2.1 L r b _ _ _ _ h₂ h₃,
      installedCubicColumns_eq c B.2.2 e.val.1 L r b _ _ h₄]
    simp only [einsteinRawPositionKernel, einsteinPositionCoefficient, exteriorWeight, ite_eq_left h,
      hForm, smul_apply, Complex.real_smul, trialPairEnergyWeights, Complex.ofReal_mul, Complex.ofReal_inv,
      div_eq_mul_inv, ← inv_pow]
    ring
  · simp only [installedMKernel_zero c B L r e.val.1 b u v h, mul_zero, einsteinRawPositionKernel,
      einsteinPositionCoefficient, exteriorWeight, ite_eq_right h, Complex.ofReal_zero, mul_zero, zero_mul]

end QG.Scalar.Scattering.ParticleCalibration
