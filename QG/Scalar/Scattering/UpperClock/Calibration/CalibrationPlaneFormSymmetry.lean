import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPlaneForm
import QG.Scalar.Scattering.DatedPackets.FittedCubicRotation

/-! Scalar sign and physical spatial rotations on the masked plane form. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Boson Boson.WhiteSymbol QG.Scalar.Binding BindingSourceRotation
  FittedEinsteinShearRotation
open private shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialPlane_nonzero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal
open private ae_plane_injective spinSign signAmp_eq raw_sign
  from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
open private rotateFibre coefficient_rotation
  from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationKernel
open private spinTriple_slots from QG.Boson.WhiteSymbol.Symmetry
open private maskedSpin maskedSpin_integrable from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPlaneForm

private theorem masked_symbol_sign (P : PlaneMask) (c : Constants) (k : Shell 3)
    (hi : Function.Injective k) (a : Spins 3) :
    P.symbol c k a * (∏ i, spinSign (a i)) = P.symbol c k a := by
  by_cases hk : k ∈ shearShell
  · simp only [PlaneMask.symbol, trialEinsteinPlaneCubic, indicator_of_mem hk,
      trialEinsteinCubicCoefficient, WhiteSymbol.average, mul_assoc]
    congr 2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.prod_comp σ (fun i => spinSign (a i))]
    exact raw_sign c (k ∘ σ) (fun i => hk.2 (σ i)) (hi.comp σ.injective) (a ∘ σ)
  · simp only [PlaneMask.symbol, trialEinsteinPlaneCubic, indicator_of_notMem hk, mul_zero, zero_mul]

theorem PlaneMask.form_sign (P : PlaneMask) (c : Constants) (v : Fin 3 → realFrameSpace) :
    P.form c (fun i => signFrame (v i)) = P.form c v := by
  rw [P.form_apply, P.form_apply]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  have hRep : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i : Fin 3,
      frameRep (signFrame (v i)) (planeTriple p i) = signAmp (frameRep (v i)) (planeTriple p i) :=
    ae_all_iff.mpr fun i => (plane_leg_quasiMeasurePreserving i).ae (signFrame_rep (v i))
  filter_upwards [hRep, ae_plane_injective] with p hrep hi
  rw [spinTriple_slots (P.symbol c) (fun i => frameRep (signFrame (v i))),
    spinTriple_slots (P.symbol c) (fun i => frameRep (v i))]
  simp only [hrep, signAmp_eq, Finset.prod_mul_distrib, ← mul_assoc, masked_symbol_sign P c _ hi]

private theorem masked_symbol_rotation (P : PlaneMask) {c : Constants} {A : Lorentz}
    (hA : A.L (1, 0) = (1, 0)) (hC : FittedEinsteinShearRotation.CubicRotation hA c)
    (k : Shell 3) (hs : k 0 + k 1 + k 2 = 0) (hn : ∀ i, k i ≠ 0)
    (hi : Function.Injective k) (f : Fin 3 → Amp) (hf : ∀ i, Screen (k i) (f i (k i))) :
    let R := (vacancyLorentzRotation A hA).val
    (∑ a, P.symbol c (R ∘ k) a * ∏ i, transformAmp A (f i) (R (k i)) (a i)) =
      ∑ a, P.symbol c k a * ∏ i, f i (k i) (a i) := by
  dsimp only
  let R := (vacancyLorentzRotation A hA).val
  have hnR (i : Fin 3) : R (k i) ≠ 0 := (map_ne_zero_iff R R.injective).2 (hn i)
  have hk : k ∈ shearShell := ⟨hs, hn⟩
  have hkR : R ∘ k ∈ shearShell := by
    refine ⟨?_, hnR⟩
    change R (k 0) + R (k 1) + R (k 2) = 0
    rw [← map_add, ← map_add, hs, map_zero]
  have h (i : Fin 3) (a : Component) :
      transformAmp A (f i) (R (k i)) a = rotateFibre R (f i (k i)) a := by
    have hscr : Screen (R.symm (R (k i))) (f i (R.symm (R (k i)))) := by
      simpa only [R.symm_apply_apply] using hf i
    rw [transformAmp_rest A hA _ (hnR i) hscr]
    change (∑ b, spinEntry R a b * f i (R.symm (R (k i))) b) = _
    simp only [R.symm_apply_apply, rotateFibre]
  change (∑ a, P.symbol c (R ∘ k) a * ∏ i, transformAmp A (f i) (R (k i)) (a i)) = _
  simp only [PlaneMask.symbol, trialEinsteinPlaneCubic, indicator_of_mem hk,
    indicator_of_mem hkR, P.radial R k, h, mul_assoc, ← Finset.mul_sum]
  exact congrArg ((P.value k : ℂ) * ·)
    (coefficient_rotation hA hC k hs hn hi (fun i => f i (k i)) hf)

theorem PlaneMask.form_rotation (P : PlaneMask) (c : Constants) (G : VacancySO3)
    (v : Fin 3 → realFrameSpace) :
    P.form c (fun i => rotationFrame (physicalRotationLorentz G)
      (physicalRotationLorentz_rest G) (v i)) = P.form c v := by
  let A := physicalRotationLorentz G
  let hA := physicalRotationLorentz_rest G
  let R := (vacancyLorentzRotation A hA).val
  let S (p : Space3 × Space3) := (R p.1, R p.2)
  let w (i : Fin 3) := rotationFrame A hA (v i)
  have hS : MeasurePreserving S volume volume := R.measurePreserving.prod R.measurePreserving
  rw [P.form_apply, P.form_apply]
  apply congrArg Complex.re
  change (∑ a, ∫ p, maskedSpin P c w a p) = ∑ a, ∫ p, maskedSpin P c v a p
  rw [← integral_finsetSum _ (fun a _ => maskedSpin_integrable P c w a),
    ← integral_finsetSum _ (fun a _ => maskedSpin_integrable P c v a)]
  calc
    _ = ∫ p, ∑ a, maskedSpin P c w a (S p) := by
      symm
      exact plane_integral_comp hS
        (integrable_finsetSum _ (fun a _ => maskedSpin_integrable P c w a)).aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      have hRep : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i : Fin 3,
          frameRep (w i) (planeTriple (S p) i) =
            transformAmp A (frameRep (v i)) (planeTriple (S p) i) :=
        hS.quasiMeasurePreserving.ae <| ae_all_iff.mpr fun i =>
          (plane_leg_quasiMeasurePreserving i).ae (rotationFrame_rep A hA (v i))
      have hScreen : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i : Fin 3,
          Screen (planeTriple p i) (frameRep (v i) (planeTriple p i)) :=
        ae_all_iff.mpr fun i => (plane_leg_quasiMeasurePreserving i).ae (frameRep_real (v i)).1.2
      filter_upwards [hRep, hScreen, trialPlane_nonzero, ae_plane_injective] with p hrep hscreen hn hi
      have hp : planeTriple (S p) = R ∘ planeTriple p := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · change -R p.1 - R p.2 = R (-p.1 - p.2)
          rw [map_sub, map_neg]
      have hs : planeTriple p 0 + planeTriple p 1 + planeTriple p 2 = 0 := by
        change p.1 + p.2 + (-p.1 - p.2) = 0
        abel
      simp only [maskedSpin, spinTriple_slots (P.symbol c) (fun i => frameRep (w i)),
        spinTriple_slots (P.symbol c) (fun i => frameRep (v i))]
      simp_rw [hrep, hp, Function.comp_apply]
      exact masked_symbol_rotation P hA (fittedEinsteinCubicRotation c G) (planeTriple p)
        hs hn hi (fun i => frameRep (v i)) hscreen

end QG.Scalar.Scattering.ParticleCalibration
