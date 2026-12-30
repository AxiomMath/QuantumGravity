import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionMarkedCoefficient
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionPairBound

/-! Absolute fixed-anchor momentum integration on the whole endpoint sectors. -/

noncomputable section
set_option quotPrecheck false
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open private rawActiveCut rawActiveCut_finite raw_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r D : ℝ) (ε : Fin 3 → Bool)
    {m : ℕ} {H : Hilbert} (S : Sectors H)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "ω" => responseCalibrationInstalledSlots ε
local notation "K" => responseCalibrationPolarizedPositionKernel c j (dyadicCut 0).rho step
  (patch L) r (radius B.1) (radius B.2.1) (unitBand j) (radius ∘ B.2.2) ω

theorem installedPolarizedMarkedKernel_momenta_raw (hL : 0 < L)
    (mark : ResponseCalibrationSevenSlots → Option Bool) (x y : H.E) (b : Space3) :
    Integrable (fun p : ResponseCalibrationRowModes (i+1) (o+1) m =>
      K mark b p.1.1 p.1.2 *
        conj (raw (S.wave (1+(o+1)+m) y) p.1.1 p.2) *
        raw (S.wave (1+(i+1)+m) x) p.1.2 p.2)
      (responseCalibrationRowMeasure (i+1) (o+1) m) := by
  let F := S.fock (c.hbar/r)
  let p := 1+(o+1)
  let n := 1+(i+1)
  let U := rawActiveCut j p
  let V := rawActiveCut j n
  have hU : MeasurableSet U := measurable_fst (trialLegSet_measurable (unitBand_measurable j) p)
  have hV : MeasurableSet V := measurable_fst (trialLegSet_measurable (unitBand_measurable j) n)
  have hy := raw_memLp F p m y
  have hx := raw_memLp F n m x
  obtain ⟨C, hC, hB, hS⟩ := installedPolarizedMarkedKernel_fixedBound c B L r ε hL
  let _ : SigmaFinite (dm p) := instSigmaFiniteModesDm p
  let _ : SigmaFinite (dm n) := instSigmaFiniteModesDm n
  let _ : SigmaFinite (dm m) := instSigmaFiniteModesDm m
  have hm := (installedPolarizedMarkedKernel_measurable c B L r ε hL mark).comp
    ((measurable_const (a := b)).prodMk
      (measurable_fst : Measurable (Prod.fst : ResponseCalibrationRowModes (i+1) (o+1) m → _)))
  exact (responseCalibration_positionPair_bound hU hV (rawActiveCut_finite j p) (rawActiveCut_finite j n)
    hy hx hC hm.aestronglyMeasurable (fun z => hB mark b z.1.1 z.1.2)
    (fun z hz => hS mark b z.1.1 z.1.2 hz)).1

theorem installedPolarizedKernel_momenta (hL : 0 < L)
    (place : Option ResponseCalibrationSevenSlots) (x y : H.E) (b : Space3) :
    Integrable (responseCalibrationRowIntegrand (m := m) S c r D ω
      (installedPolarizedKernel c B L r ε) place x y b)
      (responseCalibrationRowMeasure (i+1) (o+1) m) := by
  let P := responseCalibrationRowCut S c r D
  have h := installedPolarizedMarkedKernel_momenta_raw c B L r ε (m := m) S hL
    (responseCalibrationPositionMark ω place) (P x) (P y) b
  exact h.congr (Filter.EventuallyEq.symm (responseCalibration_rowIntegrand_markedCut (m := m) S c j (dyadicCut 0).rho step
    (patch L) r (radius B.1) (radius B.2.1) D (unitBand j) (radius ∘ B.2.2) ω place x y b))

end QG.Scalar.Scattering.ParticleCalibration
