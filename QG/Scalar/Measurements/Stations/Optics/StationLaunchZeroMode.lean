import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalWard
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalRegular
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalCurl
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalPair
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalTests
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalSchur

/-! Rotational invariants occupy only the scalar monopole coordinate. -/

noncomputable section

open Set MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Barriers (modes)
open QG.Scalar.Geometry (energyData_smul)
open scoped Classical ContDiff InnerProductSpace ComplexConjugate Matrix

namespace QG.Scalar.Measurements.Stations

open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private partnerHarmonic_zeroRotation from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly
open private rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem launchZero_mode_eq_of_degree_zero {j : ModeIndex} (h : j.degree = 0) :
    j = scalarMonopoleMode := by
  rcases j with ⟨s,l,i,hs⟩
  change l = 0 at h
  subst l
  have hType : s = .scalar := by
    by_contra hn
    exact (by decide : ¬ (2 : ℕ) ≤ 0) (hs hn)
  subst s
  have hi : i = 0 := Fin.eq_zero (i : Fin 1)
  subst i
  rfl

private theorem launchZero_fixed_coordinate {a : Amp} (ha : Amplitude a)
    (hRot : ∀ (R : QG.Scalar.Binding.VacancyRotation) f, Amplitude f →
      pairAmp a (facePastRotateAmp R.val f) = pairAmp a f)
    {j : ModeIndex} (hj : j ≠ scalarMonopoleMode) :
    areaEnclosureScreenCoordinates 0 (dialScreenPoint a ha) j = 0 := by
  apply stationSpherical_tests ha j
  intro v hv hc _
  let C (i : Fin (2*j.degree+1)) := (pairAmp (BH.mode modes {j with component := i} v) a).im
  let X : Matrix (Fin (2*j.degree+1)) (Fin (2*0+1)) ℝ := fun i _ => C i
  have hX (R : QG.Scalar.Binding.VacancyRotation) :
      QG.Scalar.Microscopic.partnerAngularRotation modes j.degree R.val.symm * X =
        X * QG.Scalar.Microscopic.partnerAngularRotation modes 0 R.val.symm := by
    ext i k
    let m : ModeIndex := {j with component := i}
    have hm : Amplitude (BH.mode modes m v) :=
      Barriers.aperture_mode_valid modes m (hv.continuous.memLp_of_hasCompactSupport hc)
    have hPair : pairAmp (facePastRotateAmp R.val (BH.mode modes m v)) a =
        pairAmp (BH.mode modes m v) a := by
      rw [← pair_conj a (facePastRotateAmp R.val (BH.mode modes m v)),
        hRot R _ hm, pair_conj]
    have hTest := stationSpherical_pair_mode R m hv hc ha
    rw [hPair] at hTest
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [X, partnerHarmonic_zeroRotation, mul_one]
    rw [show (∑ _ : Fin (2*0+1), C i) = C i from Fin.sum_univ_one (fun _ : Fin 1 => C i)]
    exact hTest.symm
  have hDegree : j.degree ≠ 0 := fun h => hj (launchZero_mode_eq_of_degree_zero h)
  exact stationSpherical_schur modes X hX j.component 0 (.inl hDegree)

/-- A valid amplitude with zero scalar monopole coordinate has zero flight mean. -/
theorem stationLaunchZero_screen {g : Amp} (hg : Amplitude g)
    (h : areaEnclosureScreenCoordinates 0 (dialScreenPoint g hg) scalarMonopoleMode = 0) :
    ∀ a : Amp, Amplitude a → (∀ (R : QG.Scalar.Binding.VacancyRotation) f, Amplitude f →
      pairAmp a (facePastRotateAmp R.val f) = pairAmp a f) → pairAmp a g = 0 := by
  intro a ha hRot
  rw [← ampLp_inner ha hg]
  change ⟪dialScreenPoint a ha, dialScreenPoint g hg⟫_ℂ = 0
  rw [← (areaEnclosureScreenCoordinates 0).inner_map_map, lp.inner_eq_tsum]
  have hZero (j : ModeIndex) :
      ⟪areaEnclosureScreenCoordinates 0 (dialScreenPoint a ha) j,
        areaEnclosureScreenCoordinates 0 (dialScreenPoint g hg) j⟫_ℂ = 0 := by
    by_cases hj : j = scalarMonopoleMode
    · subst j
      rw [h, inner_zero_right]
    · rw [launchZero_fixed_coordinate ha hRot hj, inner_zero_left]
  simp only [hZero, tsum_zero]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem launchZero_variation_congr (D : Canonical.Null.Diamond e b z) {w w' : Label}
    (h : amplitude c.hbar w' = amplitude c.hbar w) :
    faceWardVariation D w' = faceWardVariation D w := by
  have hEnergy : energyData c w' = energyData c w := congrArg (toEnergy c) h
  have hRay (t : ℝ) : energyData c (z + t • w') = energyData c (z + t • w) := by
    simp only [energyData_add, energyData_smul, hEnergy]
  simp only [faceWardVariation, hRay]

private theorem launchZero_monopole_rotate (R : QG.Scalar.Binding.VacancyRotation) (v : ℝ → ℂ) :
    facePastRotateAmp R.val (BH.mode modes scalarMonopoleMode v) =
      BH.mode modes scalarMonopoleMode v := by
  rw [stationSpherical_mode]
  change (∑ l : Fin 1, QG.Scalar.Microscopic.partnerAngularRotation modes 0 R.val.symm 0 l •
    BH.mode modes {scalarMonopoleMode with component := l} v) = _
  rw [Fin.sum_univ_one, partnerHarmonic_zeroRotation, one_smul]
  rfl

/-- Every higher odd curl of a smooth scalar monopole probe vanishes at each patch point. -/
theorem stationLaunchZero_odd (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → StationSphericalWard D →
    ∀ {w : Label} {v : ℝ → ℂ}, amplitude c.hbar w = BH.mode modes scalarMonopoleMode v →
      ∀ a ∈ D.patch, ∀ j : ModeIndex, j.type = .odd →
        stationProbeCurl D modes j (faceWardVariation D w).1 a = 0 := by
  intro D E hWard w v hAmp a ha j hj
  let F := (faceWardVariation D w).1
  let C (i : Fin (2*j.degree+1)) := stationProbeCurl D modes {j with component := i} F a
  let X : Matrix (Fin (2*j.degree+1)) (Fin (2*0+1)) ℝ := fun i _ => C i
  have hReg := stationSpherical_regular P hχ hz E w
  have hX (R : QG.Scalar.Binding.VacancyRotation) :
      QG.Scalar.Microscopic.partnerAngularRotation modes j.degree R.val.symm * X =
        X * QG.Scalar.Microscopic.partnerAngularRotation modes 0 R.val.symm := by
    ext i k
    let S := rotationInv R
    let m : ModeIndex := {j with component := i}
    obtain ⟨w',hAmp',hMix⟩ := hWard S.val w
    have hFix : amplitude c.hbar w' = amplitude c.hbar w := by
      rw [hAmp',hAmp,launchZero_monopole_rotate S v]
    rw [launchZero_variation_congr D hFix] at hMix
    have hCurl := stationSpherical_curl D modes m F F
      (fun p hp u => (hReg p hp u).1)
      (fun p hp u l => (hReg p hp u).2 modes {m with component := l} hj) S hMix a ha
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [X, partnerHarmonic_zeroRotation, mul_one]
    rw [show (∑ _ : Fin (2*0+1), C i) = C i from Fin.sum_univ_one (fun _ : Fin 1 => C i)]
    exact hCurl.symm
  have hDegree : j.degree ≠ 0 := by
    have ht : 2 ≤ j.degree := j.high (by simp [hj])
    omega
  exact stationSpherical_schur modes X hX j.component 0 (.inl hDegree)

end QG.Scalar.Measurements.Stations
