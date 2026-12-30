import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSignedCubic
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCutoffs
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMeasurable

/-! Apply the complete cubic signature to the original divided columns. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private outsideCubic_translate from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMeasurable
open private cubicValue_smul from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel
open private bandMask_support from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationTaylorTail
open private coordinates_zero_smul from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorPolarization

private theorem branch_congr_of_annulus {j : ℕ} (A : Index j) (o : Bool)
    (f g : Amp) (h : ∀ p ∈ annulus A, f p = g p) (p : Space3) (hp : p ∈ annulus A) :
    responseCalibrationCommutingBranch o f p = responseCalibrationCommutingBranch o g p := by
  have hn : -p ∈ annulus A := by simpa [annulus] using hp
  funext a
  cases o <;> simp [responseCalibrationCommutingBranch, rotateScalar, signAmp, undoScalar,
    realMate, Pi.smul_apply, h p hp, h (-p) hn]

private theorem cubic_branches_congr_of_annulus {j : ℕ} (c : Constants) (s : Fin 3 → Index j)
    (ε : Fin 3 → Bool) (f g : Fin 3 → Amp)
    (h : ∀ i p, p ∈ annulus (s i) → f i p = g i p) :
    responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
        (responseCalibrationCommutingBranch (!ε 0) (f 0))
        (responseCalibrationCommutingBranch (!ε 1) (f 1))
        (responseCalibrationCommutingBranch (!ε 2) (f 2)) =
      responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
        (responseCalibrationCommutingBranch (!ε 0) (g 0))
        (responseCalibrationCommutingBranch (!ε 1) (g 1))
        (responseCalibrationCommutingBranch (!ε 2) (g 2)) := by
  unfold responseCalibrationCubicValue
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have he : planeTriple p ∈ responseCalibrationAnnulusAssignment (radius ∘ s) ↔
      ∀ i, planeTriple p i ∈ annulus (s i) := Iff.rfl
  by_cases hp : planeTriple p ∈ responseCalibrationAnnulusAssignment (radius ∘ s)
  · have hm := he.mp hp
    unfold spinTriple
    rw [show p.1 = planeTriple p 0 from rfl, show p.2 = planeTriple p 1 from rfl,
      show -planeTriple p 0 - planeTriple p 1 = planeTriple p 2 from rfl]
    rw [congrFun (branch_congr_of_annulus (s 0) _ _ _ (h 0) _ (hm 0)) (a 0),
      congrFun (branch_congr_of_annulus (s 1) _ _ _ (h 1) _ (hm 1)) (a 1),
      congrFun (branch_congr_of_annulus (s 2) _ _ _ (h 2) _ (hm 2)) (a 2)]
  · simp only [spinTriple, responseCalibrationAnnularCubic, indicator_of_notMem hp, zero_mul]

private theorem commutingBranch_translate (o : Bool) (b : Space3) (f : Amp) :
    responseCalibrationCommutingBranch o (responseCalibrationTranslate b f) =
      responseCalibrationTranslate b (responseCalibrationCommutingBranch o f) := by
  have h (p : Space3) : conj (cis (-⟪b,p⟫_ℝ)) = cis ⟪b,p⟫_ℝ := by
    simp [cis, ← Complex.exp_conj]
  funext p a
  cases o <;> by_cases ha : a = sc <;>
    simp [responseCalibrationCommutingBranch, responseCalibrationTranslate, realMate, rotateScalar, signAmp,
      undoScalar, ha, h, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem originalColumn_valid {j : ℕ} (c : Constants) (L : ℝ) (d : Component) (k : Space3) :
    Amplitude (columnAmplitude (patch L) (fun _ => 1) (bandMask j) c d k) := by
  let Y := columnAmplitude (patch L) (fun _ => 1) (bandMask j) c d k
  have h := columnAmplitude_X (patch_measurable L) (measurable_const (a := (1 : ℝ)))
    (bandMask_measurable j) (fun _ => ⟨zero_le_one, le_rfl⟩) (bandMask_bounds j) c
    (bandMask_support j) 0 d k
  have hY : xWeight 0 Y = Y := by
    funext p
    change (bracket p ^ 0 : ℝ) • Y p = Y p
    rw [pow_zero, one_smul]
  change Amplitude (xWeight 0 Y) at h
  rw [hY] at h
  exact h

/-- On the sharp incident annuli, the field cubic branch is the original scattering
signature component at the three position columns, with exactly three divided factors. The
outgoing position phases conjugate through the branch. -/
theorem installedCubicColumns_eq {j : ℕ} (c : Constants) (s : Fin 3 → Index j)
    (ε : Fin 3 → Bool) (L r : ℝ) (b : Space3) (k : Shell 3) (d : Spins 3)
    (hk : ∀ i, k i ∈ annulus (s i)) :
    let U (i : Fin 3) := responseCalibrationLocalColumn c (patch L) r (radius (s i)) false none b (d i) (k i)
    responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s)
        (responseCalibrationCommutingBranch (!ε 0) (U 0))
        (responseCalibrationCommutingBranch (!ε 1) (U 1))
        (responseCalibrationCommutingBranch (!ε 2) (U 2)) =
      ((r : ℂ) ^ 3)⁻¹ *
        trialSignatureProject (List.finRange 3) ε ((assignedMask s).term c).form
          (fun i => cis ⟪b,k i⟫_ℝ •
            trialTaylorColumn (patch_measurable L) (measurable_const (a := (1 : ℝ)))
              (bandMask_measurable j) (fun _ => ⟨zero_le_one, le_rfl⟩)
              (bandMask_bounds j) (bandMask_compact j) c (d i) (k i)) := by
  intro U
  let Y (i : Fin 3) := cis ⟪b,k i⟫_ℝ • columnAmplitude (patch L) (fun _ => 1) (bandMask j) c (d i) (k i)
  let T (i : Fin 3) := responseCalibrationTranslate (-b) ((↑r⁻¹ : ℂ) • Y i)
  have hcol (i : Fin 3) (p : Space3) (hp : p ∈ annulus (s i)) : U i p = T i p := by
    funext a
    rw [show U i p a = _ from installedCubicColumn_eq_on_assignment c (s i) L r b (k i) p (d i) a (hk i) hp]
    simp only [T, Y, columnAmplitude, responseCalibrationTranslate, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_mul, div_eq_mul_inv]
    ring
  have hScale (i : Fin 3) :
      responseCalibrationCommutingBranch (!ε i) ((↑r⁻¹ : ℂ) • Y i) =
        (↑r⁻¹ : ℂ) • responseCalibrationCommutingBranch (!ε i) (Y i) := by
    rw [responseCalibration_commutingBranch_smul, Complex.conj_ofReal, ite_self]
  have hcoord (i : Fin 3) : coordinates 0 (Y i) = cis ⟪b,k i⟫_ℝ •
      trialTaylorColumn (patch_measurable L) (measurable_const (a := (1 : ℝ)))
        (bandMask_measurable j) (fun _ => ⟨zero_le_one, le_rfl⟩)
        (bandMask_bounds j) (bandMask_compact j) c (d i) (k i) := by
    have hn : cis ⟪b,k i⟫_ℝ ≠ 0 := Complex.exp_ne_zero _
    change coordinates 0 (cis ⟪b,k i⟫_ℝ •
      columnAmplitude (patch L) (fun _ => 1) (bandMask j) c (d i) (k i)) = _
    rw [coordinates_zero_smul _ hn]
    exact congrArg (cis ⟪b,k i⟫_ℝ • ·)
      (coordinates_columnAmplitude (patch_measurable L) (measurable_const (a := (1 : ℝ)))
        (bandMask_measurable j) (fun _ => ⟨zero_le_one, le_rfl⟩)
        (bandMask_bounds j) (bandMask_compact j) c (d i) (k i))
  have hY (i : Fin 3) : Amplitude (Y i) := amplitude_smul _ (originalColumn_valid c L _ _)
  let R := max (2 * radius (s 0)) (max (2 * radius (s 1)) (radius (s 2)))
  have hR : 0 ≤ R := (radius_pos (s 2)).le.trans ((le_max_right _ _).trans (le_max_right _ _))
  let v := min (radius (s 0)) (radius (s 1))
  have hv : 0 < v := lt_min (radius_pos _) (radius_pos _)
  have hSig := responseCalibration_installedCubic_signature c s hv hR
    (min_le_left _ _) (le_max_left _ _) (min_le_right _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    ε Y hY
  rw [cubic_branches_congr_of_annulus c s ε U T hcol]
  simp only [T, commutingBranch_translate, outsideCubic_translate, hScale, cubicValue_smul]
  rw [← hSig]
  simp only [hcoord, Complex.ofReal_inv, pow_succ, pow_zero, one_mul, mul_inv_rev]
  ring

end QG.Scalar.Scattering.ParticleCalibration
