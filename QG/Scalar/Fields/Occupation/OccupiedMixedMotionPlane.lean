import QG.Scalar.Fields.Occupation.OccupiedMixedCoherent
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
import QG.Boson.WhiteActions

/-! Symmetries of the mixed coherent cubic on the Cartesian momentum plane. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Scattering Boson.WhiteSymbol
open private ae_plane_injective spinSign signAmp_eq raw_sign
  from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
open private planeLegs_nonzero from QG.Scalar.Fields.Occupation.OccupiedCreationReadback
open private planeTriple_neg from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCubicReflection

private def mixedTests (g w : Amp) : Fin 3 → Amp :=
  ![cubicCreationTest g, cubicCreationTest g, cubicAnnihilationTest w]

private theorem mixedTests_valid {g w : Amp} (hg : Amplitude g) (hw : Amplitude w) :
    ∀ l, Amplitude (mixedTests g w l) := by
  intro l
  fin_cases l
  · change Amplitude (cubicCreationTest g)
    rw [cubicCreationTest_eq]
    exact amplitude_smul _ (mate_valid (rotate_valid hg))
  · change Amplitude (cubicCreationTest g)
    rw [cubicCreationTest_eq]
    exact amplitude_smul _ (mate_valid (rotate_valid hg))
  · exact amplitude_smul _ (rotate_valid hw)

private def mixedPlane (c : Constants) (cut : ShearCut) (j : ℕ) (g w : Amp) : ℂ :=
  ∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) (mixedTests g w) p

private theorem whiteShell_sign (c : Constants) (cut : ShearCut) (j : ℕ) (k : Shell 3)
    (hn : ∀ l, k l ≠ 0) (hi : Function.Injective k) (a : Spins 3) :
    cubicLabWhiteShell c cut j k a * (∏ l, spinSign (a l)) = cubicLabWhiteShell c cut j k a := by
  by_cases hj : cut.first ≤ j
  · simp only [cubicLabWhiteShell, ite_eq_left hj, trialEinsteinCubicCoefficient, WhiteSymbol.average,
      mul_assoc]
    congr 2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.prod_comp σ (fun l => spinSign (a l))]
    exact raw_sign c (k ∘ σ) (fun l => hn (σ l)) (hi.comp σ.injective) (a ∘ σ)
  · simp [cubicLabWhiteShell, hj]

private theorem whitePlane_sign (c : Constants) (cut : ShearCut) (j : ℕ) (u : Fin 3 → Amp) :
    (∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) (fun l => signAmp (u l)) p) =
      ∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) u p := by
  apply integral_congr_ae
  filter_upwards [planeLegs_nonzero, ae_plane_injective] with p hn hi
  simp only [cubicPlaneContraction, signAmp_eq, Finset.prod_mul_distrib, ← mul_assoc,
    whiteShell_sign c cut j _ hn hi]

private theorem mixedPlane_sign (c : Constants) (cut : ShearCut) (j : ℕ) (g w : Amp) :
    mixedPlane c cut j (signAmp g) (signAmp w) = mixedPlane c cut j g w := by
  have h : mixedTests (signAmp g) (signAmp w) = fun l => signAmp (mixedTests g w l) := by
    funext l k a
    fin_cases l <;> by_cases ha : a = sc <;>
      simp [mixedTests, cubicCreationTest, cubicAnnihilationTest_apply, signAmp, ha, mul_comm]
  unfold mixedPlane
  rw [h, whitePlane_sign]

private theorem whitePlane_mate (c : Constants) (cut : ShearCut) (j : ℕ) (u : Fin 3 → Amp) :
    (∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) (fun l => realMate (u l)) p) =
      conj (∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) u p) := by
  let R := MeasurableEquiv.neg (Space3 × Space3)
  have hR : MeasurePreserving R volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure Space3)).prod
      (Measure.measurePreserving_neg (volume : Measure Space3))
  rw [← hR.integral_comp', ← integral_conj]
  apply integral_congr_ae
  filter_upwards [planeLegs_nonzero, ae_plane_injective] with p hn hi
  simp only [R, MeasurableEquiv.neg_apply, cubicPlaneContraction, planeTriple_neg]
  simp_rw [cubicLabWhiteShell_mate c cut j _ hn hi]
  simp only [Pi.neg_apply, realMate, neg_neg, map_sum, map_mul, map_prod]

private theorem whitePlane_neg (c : Constants) (cut : ShearCut) (j : ℕ) (u : Fin 3 → Amp) :
    (∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) (fun l => -u l) p) =
      -(∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) u p) := by
  rw [← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [cubicPlaneContraction, Fin.prod_univ_three, Pi.neg_apply, neg_mul, mul_neg,
    neg_neg, Finset.sum_neg_distrib]

private theorem mixedPlane_mate (c : Constants) (cut : ShearCut) (j : ℕ) (g w : Amp) :
    mixedPlane c cut j (realMate g) (realMate w) = -conj (mixedPlane c cut j g w) := by
  have h : mixedTests (realMate g) (realMate w) =
      fun l => -signAmp (realMate (mixedTests g w l)) := by
    funext l k a
    fin_cases l <;> by_cases ha : a = sc <;>
      simp [mixedTests, cubicCreationTest, cubicAnnihilationTest_apply, cubicCreationPhase,
        signAmp, realMate, ha, Complex.conj_I]
  unfold mixedPlane
  rw [h, whitePlane_neg, whitePlane_sign, whitePlane_mate]

private theorem whitePlane_spatial (c : Constants) (cut : ShearCut) (j : ℕ)
    (y : Space3) (u : Fin 3 → Amp) :
    (∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) (fun l => spaceAmp y (u l)) p) =
      ∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) u p := by
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have hs : ∑ l, planeTriple p l = 0 := by
    rw [Fin.sum_univ_three]
    change p.1 + p.2 + (-p.1 - p.2) = 0
    abel
  have he : (∏ l, Complex.exp (-Complex.I * (⟪y, planeTriple p l⟫_ℝ : ℂ))) = 1 := by
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, ← inner_sum, hs,
      inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  simp only [cubicPlaneContraction, spaceAmp, Finset.prod_mul_distrib, he, one_mul]

private theorem mixedPlane_spatial (c : Constants) (cut : ShearCut) (j : ℕ) (y : Space3) (g w : Amp) :
    mixedPlane c cut j (spaceAmp y g) (spaceAmp y w) = mixedPlane c cut j g w := by
  have h : mixedTests (spaceAmp y g) (spaceAmp y w) = fun l => spaceAmp y (mixedTests g w l) := by
    have hc (k : Space3) :
        conj (Complex.exp (-Complex.I * (⟪y, -k⟫_ℝ : ℂ))) =
          Complex.exp (-Complex.I * (⟪y, k⟫_ℝ : ℂ)) := by
      simp [inner_neg_right, ← Complex.exp_conj]
    funext l k a
    fin_cases l
    · change cubicCreationTest (spaceAmp y g) k a = spaceAmp y (cubicCreationTest g) k a
      simp only [cubicCreationTest, spaceAmp, map_mul, hc]
      ring
    · change cubicCreationTest (spaceAmp y g) k a = spaceAmp y (cubicCreationTest g) k a
      simp only [cubicCreationTest, spaceAmp, map_mul, hc]
      ring
    · change cubicAnnihilationTest (spaceAmp y w) k a = spaceAmp y (cubicAnnihilationTest w) k a
      rw [cubicAnnihilationTest_apply]
      simp only [spaceAmp, cubicAnnihilationTest_apply]
      ring
  unfold mixedPlane
  rw [h, whitePlane_spatial]

end QG.Scalar.Fields.OccupiedSandwich
