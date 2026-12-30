import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalDiagonal
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalPair
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy

/-! Complex rotation blocks for pairings of covariant spherical amplitudes. -/

noncomputable section

open MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Binding QG.Scalar.Binding.MovingSpinOrthogonality QG.Scalar.Microscopic QG.Boson
open QG.Canonical.BH.RegularFlow (pair_congr_left)
open private rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private partnerAngularRotation_inverse from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly
open private partnerSpinFrame_cover partnerCoverRotation
  partnerCover_no_intertwiner partnerCover_scalar_commutant from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
open private rotate_pair from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private rotate_inverse from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy
open private pair_sum_right from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

set_option autoImplicit false

/-- The full complex pairing vanishes between distinct degrees and is a
scalar matrix within each degree. -/
theorem stationSpherical_blocks (H : Harmonics) {l k : ℕ}
    (x : Fin (2*l+1) → Amp) (y : Fin (2*k+1) → Amp)
    (hx : ∀ i, Amplitude (x i)) (hy : ∀ j, Amplitude (y j))
    (hX : ∀ i (R : QG.Scalar.Binding.VacancyRotation), QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (x i) =ᵐ[volume]
      ∑ a, QG.Scalar.Microscopic.partnerAngularRotation H l R.val i a • x a)
    (hY : ∀ j (R : QG.Scalar.Binding.VacancyRotation), QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (y j) =ᵐ[volume]
      ∑ a, QG.Scalar.Microscopic.partnerAngularRotation H k R.val j a • y a) :
    ∃ c : ℂ, ∀ i j, pairAmp (x i) (y j) =
      if l = k ∧ i.val = j.val then c else 0 := by
  let M : Matrix (Fin (2*l+1)) (Fin (2*k+1)) ℂ := fun i j => pairAmp (x i) (y j)
  have hM (R : QG.Scalar.Binding.VacancyRotation) :
      (partnerAngularRotation H l R.val).map Complex.ofReal * M =
        M * (partnerAngularRotation H k R.val).map Complex.ofReal := by
    ext i j
    let f (a : Fin (2*l+1)) := partnerAngularRotation H l R.val i a • x a
    let g (a : Fin (2*k+1)) := partnerAngularRotation H k R.val.symm j a • y a
    have hf (a : Fin (2*l+1)) : Amplitude (f a) := by
      simpa only [f, Complex.coe_smul] using
        amplitude_smul (partnerAngularRotation H l R.val i a : ℂ) (hx a)
    have hg (a : Fin (2*k+1)) : Amplitude (g a) := by
      simpa only [g, Complex.coe_smul] using
        amplitude_smul (partnerAngularRotation H k R.val.symm j a : ℂ) (hy a)
    have hInv : QG.Scalar.Laboratory.facePastRotateAmp R.val (QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (x i)) = x i := by
      simpa only [LinearIsometryEquiv.symm_symm] using rotate_inverse R.val.symm (x i)
    have hPair : pairAmp (QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (x i)) (y j) =
        pairAmp (x i) (QG.Scalar.Laboratory.facePastRotateAmp R.val (y j)) := by
      rw [← rotate_pair R.val (QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (x i)) (y j), hInv]
    have hYInv : QG.Scalar.Laboratory.facePastRotateAmp R.val (y j) =ᵐ[volume] ∑ a, g a := by
      simpa only [rotationInv, LinearIsometryEquiv.symm_symm, g] using hY j (rotationInv R)
    have hPairY : pairAmp (x i) (QG.Scalar.Laboratory.facePastRotateAmp R.val (y j)) =
        pairAmp (x i) (∑ a, g a) := by
      simpa only [pair_conj] using congrArg conj (pair_congr_left hYInv (x i))
    have hSum : pairAmp (∑ a, f a) (y j) = pairAmp (x i) (∑ a, g a) :=
      (pair_congr_left (hX i R) (y j)).symm.trans (hPair.trans hPairY)
    rw [← pair_conj, (pair_sum_right Finset.univ (hy j) f hf).2, map_sum,
      (pair_sum_right Finset.univ (hx i) g hg).2] at hSum
    change (∑ a, (partnerAngularRotation H l R.val i a : ℂ) * pairAmp (x a) (y j)) =
      ∑ a, pairAmp (x i) (y a) * (partnerAngularRotation H k R.val a j : ℂ)
    simpa only [f, g, pair_conj, ← Complex.coe_smul, pair_smul_right, map_mul, Complex.conj_ofReal,
      partnerAngularRotation_inverse H k R.val, Matrix.transpose_apply, mul_comm] using hSum
  have hCover (g : SU2) : partnerCoverRotation H l g * M = M * partnerCoverRotation H k g := by
    let G := MovingSpinCover.cover g
    let A := partnerAngularSpatial G.val (partnerSpinFrame_cover G).1
    have hDet : LinearMap.det A.toLinearEquiv.toLinearMap = 1 := by
      change LinearMap.det G.val.toEuclideanLin = 1
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
        (partnerSpinFrame_cover G).2]
    exact hM ⟨A,hDet⟩
  by_cases hlk : l = k
  · subst k
    obtain ⟨c,hc⟩ := partnerCover_scalar_commutant H l M hCover
    refine ⟨c,fun i j => ?_⟩
    change M i j = _
    rw [hc]
    by_cases hij : i = j
    · subst j
      simp
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hv]
  · refine ⟨0,fun i j => ?_⟩
    change M i j = _
    rw [partnerCover_no_intertwiner H hlk M hCover]
    simp [hlk]

end QG.Scalar.Measurements.Stations
