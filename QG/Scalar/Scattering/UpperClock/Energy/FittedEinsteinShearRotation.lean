import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationKernel
import QG.Scalar.Scattering.Reserves.PhysicalAxialAction

/-! Rotation covariance of the actual inverse, supplied with the
pointwise rotation identity of the original cubic kernel. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol Canonical.BH.RegularFlow QG.Scalar.Binding QG.Scalar.Geometry
open FittedEinsteinShearRotation
open private ae_plane_injective from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
open private trialEinsteinStrongSymbol trialEinsteinCubicCoefficient_measurable
  trialEinsteinCubicCoefficient_bound trialEinsteinCubicBound_pos
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private trialShearSpin_integrable_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm
open private spinTriple_slots from QG.Boson.WhiteSymbol.Symmetry

private def strongSpin (c : Constants) (v : Fin 3 → realFrameSpace)
    (a : Spins 3) (p : Space3 × Space3) : ℂ :=
  spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinStrongSymbol c k a)
    (frameRep (v 0)) (frameRep (v 1)) (frameRep (v 2)) p

private theorem strongSpin_integrable (c : Constants) (v : Fin 3 → realFrameSpace)
    (a : Spins 3) : Integrable (strongSpin c v a) := by
  have hC := (trialEinsteinCubicBound_pos c).le
  have hC' := mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hC
  exact (trialShearSpin_integrable_bound
    (trialStrongShearSymbol_measurable (trialEinsteinCubicCoefficient_measurable c) a)
    (trialShearLegWeight_memLp.const_mul _)
    (fun k => mul_nonneg hC' (trialShearLegWeight_nonneg k))
    (fun k => by
      simpa only [mul_ite] using
        (trialStrongShearSymbol_bound hC (trialEinsteinCubicCoefficient_bound c) k a))
    (a 0) (a 1) (a 2)
    (frameRep_real (v 0)).1 (frameRep_real (v 1)).1 (frameRep_real (v 2)).1).1

private theorem rotation_strongSpin {c : Constants} {A : Lorentz}
    (hA : A.L (1, 0) = (1, 0)) (hC : CubicRotation hA c) (v : Fin 3 → realFrameSpace) :
    (∑ a, ∫ p, strongSpin c (fun i => rotationFrame A hA (v i)) a p) =
      ∑ a, ∫ p, strongSpin c v a p := by
  let R := (vacancyLorentzRotation A hA).val
  let S : Space3 × Space3 → Space3 × Space3 := fun p => (R p.1, R p.2)
  have hS : MeasurePreserving S volume volume := R.measurePreserving.prod R.measurePreserving
  rw [← integral_finsetSum _ (fun a _ => strongSpin_integrable c _ a),
    ← integral_finsetSum _ (fun a _ => strongSpin_integrable c _ a)]
  calc
    _ = ∫ p, ∑ a, strongSpin c (fun i => rotationFrame A hA (v i)) a (S p) := by
      symm
      exact plane_integral_comp hS (integrable_finsetSum _ (fun a _ => strongSpin_integrable c _ a)).aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      have hRep : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i : Fin 3,
          frameRep (rotationFrame A hA (v i)) (planeTriple (S p) i) =
            transformAmp A (frameRep (v i)) (planeTriple (S p) i) :=
        hS.quasiMeasurePreserving.ae <| ae_all_iff.mpr fun i =>
          (plane_leg_quasiMeasurePreserving i).ae (rotationFrame_rep A hA (v i))
      have hScreen : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i : Fin 3,
          Screen (planeTriple p i) (frameRep (v i) (planeTriple p i)) :=
        ae_all_iff.mpr fun i => (plane_leg_quasiMeasurePreserving i).ae (frameRep_real (v i)).1.2
      have hNonzero : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ i : Fin 3, planeTriple p i ≠ 0 :=
        ae_all_iff.mpr fun i => (plane_leg_quasiMeasurePreserving i).ae
          (Measure.ae_ne (volume : Measure Space3) 0)
      filter_upwards [hRep, hScreen, hNonzero, ae_plane_injective] with p hrep hscreen hn hi
      have hp : planeTriple (S p) = fun i => R (planeTriple p i) := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · change -R p.1 - R p.2 = R (-p.1 - p.2)
          rw [map_sub, map_neg]
      have hs : planeTriple p 0 + planeTriple p 1 + planeTriple p 2 = 0 := by
        change p.1 + p.2 + (-p.1 - p.2) = 0
        abel
      simp only [strongSpin, spinTriple_slots _ (fun i => frameRep (rotationFrame A hA (v i))),
        spinTriple_slots _ (fun i => frameRep (v i))]
      simp_rw [hrep, hp]
      exact strong_symbol_rotation hA hC (planeTriple p) hs hn hi
        (fun i => frameRep (v i)) hscreen

private theorem strongRiesz_rotation {c : Constants} {A : Lorentz}
    (hA : A.L (1, 0) = (1, 0)) (hC : CubicRotation hA c) (u v : realFrameSpace) :
    trialEinsteinStrongRiesz c (rotationFrame A hA u) (rotationFrame A hA v) =
      rotationFrame A hA (trialEinsteinStrongRiesz c u v) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨w, rfl⟩ := rotationFrame_onto A hA w
  refine (trialEinsteinStrongRiesz_inner c _ _ _).trans
    (Eq.trans ?_ ((trialEinsteinStrongRiesz_inner c u v w).symm.trans
      (rotationFrame_inner A hA _ _).symm))
  apply congrArg (fun z : ℂ => (3 / (2 * Real.sqrt 2)) * z.re)
  exact rotation_strongSpin hA hC ![u, v, w]

private theorem inverse_rotation {c : Constants} {A : Lorentz} (hA : A.L (1, 0) = (1, 0))
    (hC : CubicRotation hA c) {y : Amp} (hy : X 2 y) :
    trialEinsteinInverse c (transformAmp A y) =ᵐ[volume] transformAmp A (trialEinsteinInverse c y) := by
  let R := (vacancyLorentzRotation A hA).val
  have hrad (k : Space3) : bracket (R.symm k) = bracket k := by simp [bracket, R.symm.norm_map]
  have hweight : xWeight 2 (transformAmp A y) = transformAmp A (xWeight 2 y) :=
    rotation_weight A hA _ (fun k => congrArg (· ^ (2 : ℕ)) (hrad k)) y
  have hy' : X 2 (transformAmp A y) := by
    change Amplitude (xWeight 2 (transformAmp A y))
    rw [hweight]
    exact transform_valid A hy
  simp only [trialEinsteinInverse, trialStrongWhiteInput_coordinates hy,
    trialStrongWhiteInput_coordinates hy', hweight, shift_rotation A hA hy, strongRiesz_rotation hA hC]
  let w := trialEinsteinStrongRiesz c (shift (xWeight 2 y)) (shift (xWeight 2 y))
  change transformAmp A y - trialEnergyConfiguration (rotationFrame A hA w) =ᵐ[volume]
    (transformAmpLinear A) (y - trialEnergyConfiguration w)
  rw [map_sub]
  apply EventuallyEq.sub EventuallyEq.rfl
  change weightedAmp (configuration (rotationFrame A hA w)) _ =ᵐ[volume]
    transformAmp A (weightedAmp (configuration w) _)
  rw [← rotation_weight A hA _ (fun k => congrArg (fun r : ℝ => (r ^ 2)⁻¹) (hrad k))]
  filter_upwards [rotationFrame_configuration A hA w] with k hk
  simp only [weightedAmp, hk]

/-- The actual inverse shear commutes almost everywhere with the physical spatial
rotation on screened order-two data, given the pointwise cubic rotation law. -/
theorem trialEinsteinInverse_rotation {c : Constants} (g : VacancySO3)
    (hC : CubicRotation (physicalRotationLorentz_rest g) c)
    {y : Amp} (hy : X 2 y) :
    trialEinsteinInverse c (transformAmp (physicalRotationLorentz g) y) =ᵐ[volume]
      transformAmp (physicalRotationLorentz g) (trialEinsteinInverse c y) :=
  inverse_rotation (physicalRotationLorentz_rest g) hC hy

end QG.Scalar.Scattering
