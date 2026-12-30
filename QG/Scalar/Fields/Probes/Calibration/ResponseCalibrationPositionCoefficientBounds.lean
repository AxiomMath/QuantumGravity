import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledPolarizedMatrix
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMarkedCut

/-! Fixed-stage bounds for the selected polarized coefficient, before
multiplying by the selected occurrence's polarization weight. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private cis_add_delay norm_cis_delay measurable_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private spinDelta spinTensor from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
open private trialPairEnergyWeights from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient
open private installedMKernel_form installedMKernel_zero outsidePair_eq
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledPolarizedCoefficient
open private trialSignedTail_eq from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
open private trialSlotProject trialSlotProject_eigen trialSlotProject_preserves
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization
open private castModes castModes_preserving from QG.Boson.Removal.Pair.Lift
open private castModes_apply raw_castModes from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledPolarizedMatrix
open private installedRawSpinKernel_measurable installedShellSum_measurable
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
private def fullSignature : TrialTaylorForm 3 :=
  trialSignatureProject (List.finRange 3) ε ((assignedMask B.2.2).term c).form

local notation "A" => fullSignature c B ε

private theorem fullSignature_eigen (t : Fin 3) : TrialSlotEigen A t (ε t) := by
  have project (xs : List (Fin 3)) (h : t ∈ xs) (T : TrialTaylorForm 3) :
      TrialSlotEigen (trialSignatureProject xs ε T) t (ε t) := by
    induction xs with
    | nil => simp at h
    | cons x xs ih =>
      change TrialSlotEigen (trialSlotProject x (ε x) (trialSignatureProject xs ε T)) t (ε t)
      by_cases e : x = t
      · subst x
        exact trialSlotProject_eigen _ _ _
      · exact trialSlotProject_preserves e _ _ (ih (by exact (List.mem_cons.mp h).resolve_left (Ne.symm e)))
  exact project _ (by simp) _

set_option maxHeartbeats 1000000 in

theorem installedPolarizedKernel_coefficient (_hL : 0 < L) (b : Space3)
    (u : Modes (o+2)) (v : Modes (i+2)) :
    installedPolarizedKernel c B L r ε b (responseCalibrationInstalledOut ε u)
      (responseCalibrationInstalledIn ε v) =
      ((r : ℂ)^7)⁻¹ * (fourierNormalization : ℂ)^2 *
        cis ⟪b,(∑ t, v.1 t) - ∑ t, u.1 t⟫_ℝ * coefficient B ε L A c u.2 v.2 (u.1,v.1) := by
  by_cases h : assigned B ε (u.1,v.1)
  · have hAssigned := h
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    rw [installedMKernel_form, outsidePair_eq c B.1 r b _ _ _ _ h₀ h₁,
      installedInnerPair_eq c B.2.1 L r b _ _ _ _ h₂ h₃,
      installedCubicColumns_eq c B.2.2 ε L r b _ _ h₄]
    dsimp only
    have hPhase := trialLocalizedTaylorCoeff_phase (patch_measurable L)
      (measurable_const (a := (1 : ℝ))) (bandMask_measurable j)
      (fun _ => ⟨zero_le_one, le_rfl⟩) (bandMask_bounds j) (bandMask_compact j)
      A (fullSignature_eigen c B ε) c (trialSignedTail ε u.2 v.2) (trialSignedTail ε u.1 v.1) b
    unfold fullSignature at hPhase
    rw [hPhase]
    rw [← trialSignedTail_full_sum ε u.1 v.1, inner_add_right, inner_add_right,
      cis_add_delay, cis_add_delay]
    unfold coefficient density spinTensor column tailKernel
    simp_rw [← trialSignedTail_eq]
    simp only [Fin.tail, Fin.succ_zero_eq_one, exteriorWeight, ite_eq_left hAssigned,
      trialPairEnergyWeights, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, ← inv_pow]
    unfold fullSignature
    ring
  · rw [installedMKernel_zero c B L r ε b u v h]
    simp only [coefficient, exteriorWeight, ite_eq_right h, Complex.ofReal_zero, zero_mul, mul_zero]

end QG.Scalar.Scattering.ParticleCalibration

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet

open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private norm_cis_delay measurable_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private castModes from QG.Boson.Removal.Pair.Lift
open private castModes_apply from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledPolarizedMatrix
open private installedRawSpinKernel_measurable installedShellSum_measurable
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "A" => fullSignature c B ε

theorem installedPolarizedKernel_measurable (hL : 0 < L) :
    Measurable (fun z : Space3 × (Modes (1+(o+1)) × Modes (1+(i+1))) =>
      installedPolarizedKernel c B L r ε z.1 z.2.1 z.2.2) := by
  let ho : o+2 = 1+(o+1) := by omega
  let hi : i+2 = 1+(i+1) := by omega
  let J := (MeasurableEquiv.refl Space3).prodCongr ((castModes ho).prodCongr (castModes hi))
  let F := fun z : Space3 × (Modes (1+(o+1)) × Modes (1+(i+1))) =>
    installedPolarizedKernel c B L r ε z.1 z.2.1 z.2.2
  suffices h : Measurable (F ∘ J) by
    simpa only [Function.comp_def, J.apply_symm_apply] using h.comp J.symm.measurable
  change Measurable fun z : Space3 × (Modes (o+2) × Modes (i+2)) =>
    installedPolarizedKernel c B L r ε z.1 (castModes ho z.2.1) (castModes hi z.2.2)
  simp_rw [show ∀ u, castModes ho u = responseCalibrationInstalledOut ε u from castModes_apply ho,
    show ∀ v, castModes hi v = responseCalibrationInstalledIn ε v from castModes_apply hi,
    installedPolarizedKernel_coefficient c B L r ε hL]
  let Z := Space3 × (Modes (o+2) × Modes (i+2))
  have hOut : Measurable (fun z : Z => ∑ t, z.2.1.1 t) :=
    (installedShellSum_measurable (o+2)).comp measurable_snd.fst.fst
  have hIn : Measurable (fun z : Z => ∑ t, z.2.2.1 t) :=
    (installedShellSum_measurable (i+2)).comp measurable_snd.snd.fst
  have hPhase := measurable_cis_delay (measurable_fst.inner (hIn.sub hOut))
  exact (hPhase.const_mul (((r : ℂ)^7)⁻¹ * (fourierNormalization : ℂ)^2)).mul
    ((installedRawSpinKernel_measurable (o+2) (i+2) (coefficient B ε L A c)
      (coefficient_measurable B ε L A c hL)).comp measurable_snd)

theorem installedPolarizedKernel_fixedBound (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ b u v, ‖installedPolarizedKernel c B L r ε b u v‖ ≤ C) ∧
      ∀ b u v, installedPolarizedKernel c B L r ε b u v ≠ 0 →
        u.1 ∈ trialLegSet (unitBand j) (1+(o+1)) ∧
        v.1 ∈ trialLegSet (unitBand j) (1+(i+1)) := by
  let ho : o+2 = 1+(o+1) := by omega
  let hi : i+2 = 1+(i+1) := by omega
  obtain ⟨C, hC, hBound⟩ := exists_coefficient_bound B ε L A c hL
  let M := ‖((r : ℂ)^7)⁻¹ * (fourierNormalization : ℂ)^2‖
  refine ⟨M * C, mul_nonneg (norm_nonneg _) hC, ?_, ?_⟩
  · intro b u v
    obtain ⟨u, rfl⟩ := (castModes ho).surjective u
    obtain ⟨v, rfl⟩ := (castModes hi).surjective v
    rw [castModes_apply ho, castModes_apply hi]
    change ‖installedPolarizedKernel c B L r ε b (responseCalibrationInstalledOut ε u)
      (responseCalibrationInstalledIn ε v)‖ ≤ _
    rw [installedPolarizedKernel_coefficient c B L r ε hL, norm_mul, norm_mul, norm_cis_delay, mul_one]
    exact mul_le_mul_of_nonneg_left (hBound u.2 v.2 (u.1,v.1)) (norm_nonneg _)
  · intro b u v
    obtain ⟨u, rfl⟩ := (castModes ho).surjective u
    obtain ⟨v, rfl⟩ := (castModes hi).surjective v
    rw [castModes_apply ho, castModes_apply hi]
    change installedPolarizedKernel c B L r ε b (responseCalibrationInstalledOut ε u)
      (responseCalibrationInstalledIn ε v) ≠ 0 → _
    rw [installedPolarizedKernel_coefficient c B L r ε hL]
    intro hn
    have hK : coefficient B ε L A c u.2 v.2 (u.1,v.1) ≠ 0 := by
      intro hz
      exact hn (by rw [hz, mul_zero])
    obtain ⟨hu, hv⟩ := coefficient_support B ε L A c u.2 v.2 hK
    exact ⟨fun t => hu (Fin.cast ho.symm t), fun t => hv (Fin.cast hi.symm t)⟩

end QG.Scalar.Scattering.ParticleCalibration
