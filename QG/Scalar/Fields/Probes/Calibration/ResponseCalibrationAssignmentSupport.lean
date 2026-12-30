import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledEntryPrice
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnchor

/-! Annulus geometry of the installed assignment table. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry Canonical.RadialDelay
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private gatedSliceDifference entry_hasSum_sliceDifference from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledEntryPrice

/-- A literal assignment can contribute only on its original conserving
plane. This predicate includes no assumptions on the realization. -/
def responseCalibrationAssignmentSupported {j : ℕ} (a : Fin 3 → Index j) : Prop :=
  ∃ k : Shell 3, (∑ i, k i = 0) ∧ (assignedMask a).value k ≠ 0

def responseCalibrationRingIndex {j : ℕ} (a : Index j) : ℤ :=
  (a.val : ℤ) - (responseCalibrationWidth j : ℤ)

def responseCalibrationAnchorRings : Finset ℤ := Finset.Ico (-4 : ℤ) 1

def responseCalibrationThirdRings (j : ℕ) : Finset ℤ :=
  (responseCalibrationRetainedRings j).filter (· < 1)

theorem responseCalibration_assignment_supported_order {j : ℕ} (a : Fin 3 → Index j)
    (ha : responseCalibrationAssignmentSupported a) :
    ∃ σ : Equiv.Perm (Fin 3),
      responseCalibrationRingIndex (a (σ 0)) ∈ responseCalibrationAnchorRings ∧
      responseCalibrationRingIndex (a (σ 1)) ∈ responseCalibrationAnchorRings ∧
      responseCalibrationRingIndex (a (σ 2)) ∈ responseCalibrationThirdRings j := by
  obtain ⟨k, hk, hMask⟩ := ha
  obtain ⟨hUpper,i,l,hil,hi,hl⟩ := responseCalibration_assignedMask_anchors a hk hMask
  let e := Equiv.swap (0 : Fin 3) i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have hl₀ : (0 : Fin 3) ≠ e.symm l := by
    intro h
    exact hil (he.symm.trans ((congrArg e h).trans (e.apply_symm_apply _)))
  let f := Equiv.swap (1 : Fin 3) (e.symm l)
  let σ := f.trans e
  have h₀ : σ 0 = i := by
    change e (Equiv.swap (1 : Fin 3) (e.symm l) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hl₀, he]
  have h₁ : σ 1 = l := by
    change e (Equiv.swap (1 : Fin 3) (e.symm l) 1) = l
    rw [Equiv.swap_apply_left, e.apply_symm_apply]
  refine ⟨σ, by rw [h₀]; exact hi, by rw [h₁]; exact hl, ?_⟩
  obtain ⟨hR, hEq⟩ := responseCalibration_assignedRing (a (σ 2))
  refine Finset.mem_filter.mpr ⟨hR, ?_⟩
  apply (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
  rw [zpow_one, ← show radius (a (σ 2)) = (2 : ℝ)^responseCalibrationRingIndex (a (σ 2)) from hEq]
  exact hUpper _

private theorem no_assignmentSupport_cubic_zero (c : Constants) {j : ℕ}
    (a : Fin 3 → Index j) (ha : ¬ responseCalibrationAssignmentSupported a)
    (f g h : Amp) :
    responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ a) f g h = 0 := by
  have hPlane (p : Space3 × Space3) : ∑ i, planeTriple p i = 0 := by
    rw [Fin.sum_univ_three]
    change p.1 + p.2 + (-p.1-p.2) = 0
    abel
  have hEq (k : Shell 3) (d : Spins 3) :
      responseCalibrationAnnularCubic c j (dyadicCut 0).rho step (radius ∘ a) k d =
        ((assignedMask a).value k : ℂ) * trialEinsteinPlaneCubic c k d := by
    by_cases hA : ∀ i, k i ∈ annulus (a i)
    · rw [responseCalibrationAnnularCubic, indicator_of_mem (show k ∈ responseCalibrationAnnulusAssignment
        (radius ∘ a) from hA)]
      unfold responseCalibrationPlaneCubic
      change _ = ((({p : Shell 3 | ∀ i, p i ∈ annulus (a i)}).indicator
        (fun p => (dyadicCut 0).rho (Real.sqrt (∑ i, ‖p i‖^2)) *
          ∏ i, step ((j : ℝ)^100 * ‖p i‖)) k : ℝ) : ℂ) * _
      rw [indicator_of_mem (show k ∈ {p : Shell 3 | ∀ i, p i ∈ annulus (a i)} from hA)]
    · rw [responseCalibrationAnnularCubic, indicator_of_notMem (show k ∉ responseCalibrationAnnulusAssignment
        (radius ∘ a) from hA)]
      change 0 = ((({p : Shell 3 | ∀ i, p i ∈ annulus (a i)}).indicator
        (fun p => (dyadicCut 0).rho (Real.sqrt (∑ i, ‖p i‖^2)) *
          ∏ i, step ((j : ℝ)^100 * ‖p i‖)) k : ℝ) : ℂ) * _
      rw [indicator_of_notMem (show k ∉ {p : Shell 3 | ∀ i, p i ∈ annulus (a i)} from hA),
        Complex.ofReal_zero, zero_mul]
  unfold responseCalibrationCubicValue
  apply Finset.sum_eq_zero
  intro d _
  have hZero (p : Space3 × Space3) :
      ((assignedMask a).value (planeTriple p)) = 0 := by
    by_contra hp
    exact ha ⟨_, hPlane p, hp⟩
  simp only [spinTriple, hEq, hZero, Complex.ofReal_zero, zero_mul, integral_zero]

theorem einsteinKernel_gatedEntry_no_assignmentSupport {c : Constants} (x : Realized c)
    (W : Windows) (start cap D : ℝ) (hD : 0 ≤ D) (d : ℕ)
    (hl : Late c W d) (B : Assignment (W.stage ((2 : ℝ)^d))) {L : ℝ} (hL : 0 < L)
    (e : {e // e ∈ terms c B}) (hB : ¬ responseCalibrationAssignmentSupported B.2.2)
    (v w : x.H.E) :
    let P := x.F.energy.P (Icc 0 D)
    let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
    let T := einsteinKernel c B hL e
    ⟪P (E w), T.entry x W start cap d (P v)⟫_ℂ -
      ⟪P w, T.entry x W start cap d (P (E v))⟫_ℂ = 0 := by
  intro P E T
  have hRow := einsteinKernel_gatedSlice_selectedCommutator B hL e x W start cap hD d
  have hZero (z : ℕ × ℕ) (u t : x.H.E) : gatedSliceDifference x W start cap D d T z u t = 0 := by
    obtain ⟨_, hK⟩ := installedPolarizedKernel_positionRowBounds (fockCoordinates x.F) c B L
      ((2 : ℝ)^d) D e.val.1 (z.1+z.2) hL (by positivity)
    unfold gatedSliceDifference
    rw [hRow z.1 z.2 hK u t]
    have hC := no_assignmentSupport_cubic_zero c B.2.2 hB
    simp only [responseCalibrationPolarizedRow, responseCalibrationPositionRow,
      responseCalibrationRowIntegrand, responseCalibrationPolarizedPositionKernel,
      hC, mul_zero, zero_mul, ite_self, integral_zero, Finset.sum_const_zero]
  have hS := entry_hasSum_sliceDifference x W start cap D d T hl v w
  exact hS.unique ((show HasSum (fun _ : ℕ × ℕ => (0 : ℂ)) 0 from hasSum_zero).congr_fun fun z => by
    rw [hZero z v w, hZero z w v, map_zero, sub_zero])

end QG.Scalar.Scattering.ParticleCalibration
