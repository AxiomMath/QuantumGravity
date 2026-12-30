import QG.Scalar.Fields.Occupation.OccupiedMixedMotionPlane
import QG.Scalar.Scattering.DatedPackets.FittedCubicRotation

/-! Rest-Lorentz covariance of the screened mixed coherent density. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Scattering QG.Scalar.Binding BindingSourceRotation QG.Scalar.Geometry FittedEinsteinShearRotation
open private mixedPlane mixedTests mixedTests_valid
  from QG.Scalar.Fields.Occupation.OccupiedMixedMotionPlane
open private ae_plane_injective from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
open private planeLegs_nonzero from QG.Scalar.Fields.Occupation.OccupiedCreationReadback
open private weightTerm radialTerm radius from QG.Boson.Dyadic
open private legScale from QG.Boson.WhiteSymbol.Scaling
open private coefficient_rotation rotateFibre from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationKernel
open private transform_mate undo_transform from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationFrame

private theorem whiteShell_rotation {A : Lorentz} (hA : A.L (1, 0) = (1, 0))
    (c : Constants) (cut : ShearCut) (j : ℕ) (k : Shell 3)
    (hs : k 0 + k 1 + k 2 = 0) (hn : ∀ l, k l ≠ 0) (hi : Function.Injective k)
    (u : Fin 3 → Amp) (hu : ∀ l, Screen (k l) (u l (k l))) :
    let R := (vacancyLorentzRotation A hA).val
    (∑ a : Spins 3, cubicLabWhiteShell c cut j (fun l => R (k l)) a *
      ∏ l, transformAmp A (u l) (R (k l)) (a l)) =
      ∑ a : Spins 3, cubicLabWhiteShell c cut j k a * ∏ l, u l (k l) (a l) := by
  intro R
  by_cases hj : cut.first ≤ j
  · have hr : weightTerm cut (fun l => R (k l)) (j-cut.first) = weightTerm cut k (j-cut.first) := by
      simp only [weightTerm, radialTerm, radius, R.norm_map]
    have hleg : legScale c (fun l => R (k l)) = legScale c k := by
      simp only [legScale, R.norm_map]
    have hC : CubicRotation hA c :=
      fun k _ hn f hf => CubicRotation.cubicKernel_rest hA c hn hf
    have hv (l : Fin 3) (a : Component) :
        transformAmp A (u l) (R (k l)) a = rotateFibre R (u l (k l)) a := by
      have hnr : R (k l) ≠ 0 := (map_ne_zero_iff R R.injective).2 (hn l)
      have hs' : Screen (R.symm (R (k l))) (u l (R.symm (R (k l)))) := by simpa using hu l
      rw [transformAmp_rest A hA _ hnr hs']
      simp [rotateFibre, R]
    simp only [cubicLabWhiteShell, ite_eq_left hj, hr, hleg, mul_assoc, ← Finset.mul_sum, hv]
    exact congrArg (_ * ·) (coefficient_rotation hA hC k hs hn hi (fun l => u l (k l)) hu)
  · simp [cubicLabWhiteShell, hj]

private theorem rotateScalar_transform {A : Lorentz} (hA : A.L (1, 0) = (1, 0))
    {f : Amp} (hf : Amplitude f) :
    rotateScalar (transformAmp A f) =ᵐ[volume] transformAmp A (rotateScalar f) := by
  have he (v : Amp) : rotateScalar v = undoScalar (undoScalar (undoScalar v)) := by
    funext k a
    by_cases ha : a = sc <;>
      simp [rotateScalar, undoScalar, signAmp, ha, ← mul_assoc, Complex.I_mul_I]
  rw [he f, he (transformAmp A f)]
  exact (undo_congr (undo_congr (undo_transform A hA hf))).trans
    ((undo_congr (undo_transform A hA (undo_valid hf))).trans
      (undo_transform A hA (undo_valid (undo_valid hf))))

private theorem mixedTests_rotation {A : Lorentz} (hA : A.L (1, 0) = (1, 0))
    {g w : Amp} (hg : Amplitude g) (hw : Amplitude w) (l : Fin 3) :
    mixedTests (transformAmp A g) (transformAmp A w) l =ᵐ[volume]
      transformAmp A (mixedTests g w l) := by
  have hC : cubicCreationTest (transformAmp A g) =ᵐ[volume] transformAmp A (cubicCreationTest g) := by
    rw [cubicCreationTest_eq, cubicCreationTest_eq]
    conv_rhs => change transformAmpLinear A (Complex.I • realMate (rotateScalar g))
    rw [map_smul]
    have hr : realMate (rotateScalar (transformAmp A g)) =ᵐ[volume]
        realMate (transformAmp A (rotateScalar g)) := by
      filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        (rotateScalar_transform hA hg)] with k hk
      funext a
      exact congrArg (starRingEnd ℂ) (congrFun hk a)
    exact (hr.trans (transform_mate A hA (rotate_valid hg))).const_smul _
  have hA' : cubicAnnihilationTest (transformAmp A w) =ᵐ[volume]
      transformAmp A (cubicAnnihilationTest w) := by
    unfold cubicAnnihilationTest
    conv_rhs => change transformAmpLinear A ((-Complex.I) • rotateScalar w)
    rw [map_smul]
    exact (rotateScalar_transform hA hw).const_smul _
  fin_cases l
  · exact hC
  · exact hC
  · exact hA'

private theorem mixedPlane_rotation {A : Lorentz} (hA : A.L (1, 0) = (1, 0))
    (c : Constants) (cut : ShearCut) (j : ℕ) {g w : Amp} (hg : Amplitude g) (hw : Amplitude w) :
    mixedPlane c cut j (transformAmp A g) (transformAmp A w) = mixedPlane c cut j g w := by
  let R := (vacancyLorentzRotation A hA).val
  let S : Space3 × Space3 → Space3 × Space3 := fun p => (R p.1, R p.2)
  let u := mixedTests g w
  let v := mixedTests (transformAmp A g) (transformAmp A w)
  have hS : MeasurePreserving S volume volume := R.measurePreserving.prod R.measurePreserving
  unfold mixedPlane
  change (∫ p, cubicPlaneContraction (cubicLabWhiteShell c cut j) v p) = _
  rw [← plane_integral_comp hS
    (cubicLabWhiteShell_plane_integrable c cut j v
      (mixedTests_valid (transform_valid A hg) (transform_valid A hw))).aestronglyMeasurable]
  apply integral_congr_ae
  have hRep : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ l,
      v l (planeTriple (S p) l) = transformAmp A (u l) (planeTriple (S p) l) :=
    hS.quasiMeasurePreserving.ae <| ae_all_iff.mpr fun l =>
      (plane_leg_quasiMeasurePreserving l).ae (mixedTests_rotation hA hg hw l)
  have hScreen : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ l,
      Screen (planeTriple p l) (u l (planeTriple p l)) :=
    ae_all_iff.mpr fun l => (plane_leg_quasiMeasurePreserving l).ae (mixedTests_valid hg hw l).2
  filter_upwards [hRep, hScreen, planeLegs_nonzero, ae_plane_injective] with p hrep hscreen hn hi
  have hp : planeTriple (S p) = fun l => R (planeTriple p l) := by
    funext l
    fin_cases l
    · rfl
    · rfl
    · change -R p.1 - R p.2 = R (-p.1 - p.2)
      rw [map_sub, map_neg]
  have hs : planeTriple p 0 + planeTriple p 1 + planeTriple p 2 = 0 := by
    change p.1 + p.2 + (-p.1 - p.2) = 0
    abel
  simp only [cubicPlaneContraction]
  simp_rw [hrep, hp]
  exact whiteShell_rotation hA c cut j _ hs hn hi u hscreen

end QG.Scalar.Fields.OccupiedSandwich
