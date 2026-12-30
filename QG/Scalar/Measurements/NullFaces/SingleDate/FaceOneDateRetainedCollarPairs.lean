import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRetainedCollarErrors
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateWeightedGramInverse
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalMotion

/-! Real-mate canonical quadratures of the actual retained collar modes. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels QG.Canonical.InstalledSupply
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace QG.Scalar.Laboratory

open QG.Geometry (transverseBlock transverseBlock_apply transverseTest)
open QG.Scalar.Binding (CollarCauchyRead)
open QG.Scalar.Binding.PressureFillingCauchyInverse (sliceOfPotentials cutSlice)
open QG.Scalar.Binding.PressureFillingClosedTensorRead (workingBand_screened)
open QG.Scalar.Binding.PressureFillingDifferentialTT (reconstruct)
open QG.Scalar.Binding.PressureFillingGateCovariance (componentRealMate)
open QG.Scalar.Binding.PressureFillingOneParticle (physicalAmp physicalAmp_valid physicalAmp_pair screened)
open QG.Scalar.Binding.PressureFillingPhysicalMotion (screenedMate)
open QG.Scalar.Binding.PressureFillingRetainedRange (retained)
open QG.Scalar.Binding.PressureFillingSmoothCollarMomentum (gatedCollarMomentum gatedCollarMomentum_spec)
open private cauchyPart from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCauchyInverse
open private physicalAmp_mate from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalMotion
open private weightedSlice_mate from QG.Boson.Labels

/-- A real-mate fixed direction of the original retained projection has a
pointwise real-mate fixed smooth representative in the physical chart. -/
theorem oneDate_retainedCollar_momentum_mate {b K l u r R ℓ : ℝ}
    (G : OneDateMarkedCollarProjection b K l u r R)
    (hK : 0 < K) (hℓ : 0 < ℓ) (hl : 0 < l) (hu : 0 ≤ u)
    (v : retained G.basis G.keep) (hv : componentRealMate v = v) :
    realMate (gatedCollarMomentum (l/2) (2*u) (l^2/2) K ℓ (G.lift v)) =
      gatedCollarMomentum (l/2) (2*u) (l^2/2) K ℓ (G.lift v) := by
  let f := gatedCollarMomentum (l/2) (2*u) (l^2/2) K ℓ (G.lift v)
  have hvBand := G.output_band v
  rw [Submodule.starProjection_mem_subspace_eq_self v] at hvBand
  let s : screened := ⟨v, workingBand_screened _ _ _ _ hvBand⟩
  have hs : screenedMate s = s := Subtype.ext hv
  have hMate := physicalAmp_mate hℓ s
  rw [hs] at hMate
  have hEq : f =ᵐ[volume] physicalAmp ℓ s := oneDate_retainedCollar_momentum_ae G hK hℓ hl hu v
  have hReflect : realMate f =ᵐ[volume] realMate (physicalAmp ℓ s) := by
    filter_upwards [(Measure.measurePreserving_neg (μ := (volume : Measure Space3))).quasiMeasurePreserving.ae hEq]
      with k hk
    funext i
    change conj (f (-k) i) = conj (physicalAmp ℓ s (-k) i)
    rw [congrFun hk i]
  have hSmooth := (gatedCollarMomentum_spec hK hℓ (by positivity : 0 < l/2)
    (by positivity : 0 ≤ 2*u) (by positivity : 0 < l^2/2) G.gate (G.lift v)
    Metric.isBounded_ball (G.lift_support v)).1
  have hfCont : Continuous f := hSmooth.continuous
  have hmCont : Continuous (realMate f) := continuous_pi fun i =>
    Complex.continuous_conj.comp ((continuous_pi_iff.mp hfCont i).comp continuous_neg)
  exact (hmCont.ae_eq_iff_eq volume hfCont).mp (hReflect.trans (hMate.symm.trans hEq.symm))

theorem oneDate_cutSlice_zero (χ : Test) : cutSlice χ 0 0 = 0 := by
  have hBlock (i j : Axis) : transverseBlock i j 0 = 0 := by
    apply Subtype.ext
    funext a b
    simp [transverseBlock_apply, transverseTest]
  simp [cutSlice, sliceOfPotentials, reconstruct, hBlock]

private theorem oneDate_test_zero_of_fourier_zero (q : Test)
    (h : ∀ k, transformSchwartz q k = 0) : q = 0 := by
  apply transformSchwartz_injective
  rw [map_zero]
  ext k
  exact h k

theorem oneDate_collarCauchy_even {ℏ : ℝ} {f : Amp} {q p : Test} {Q P : TensorTest}
    (hRead : CollarCauchyRead ℏ f q p Q P) (hm : realMate f = f) : p = 0 ∧ P = 0 := by
  refine ⟨oneDate_test_zero_of_fourier_zero p fun k => ?_, funext fun i => funext fun j => ?_⟩
  · rw [hRead.momentumScalar]; simp [cauchyPart, hm]
  · apply oneDate_test_zero_of_fourier_zero
    intro k
    rw [hRead.momentumTensor]; simp [cauchyPart, hm]

theorem oneDate_collarCauchy_odd {ℏ : ℝ} {f : Amp} {q p : Test} {Q P : TensorTest}
    (hRead : CollarCauchyRead ℏ f q p Q P) (hm : realMate f = -f) : q = 0 ∧ Q = 0 := by
  refine ⟨oneDate_test_zero_of_fourier_zero q fun k => ?_, funext fun i => funext fun j => ?_⟩
  · rw [hRead.positionScalar]; simp [cauchyPart, hm]
  · apply oneDate_test_zero_of_fourier_zero
    intro k
    rw [hRead.positionTensor]; simp [cauchyPart, hm]

theorem oneDate_position_amplitude_even {ℏ : ℝ} (hℏ : 0 < ℏ) (q : Slice) :
    realMate (amplitude ℏ (q, 0)) = amplitude ℏ (q, 0) := by
  rw [amplitude_eq_weighted hℏ]
  have hZero : weightedSlice momentumWeight 0 = 0 := by ext k i; simp [weightedSlice, fourierSlice_zero]
  have hScale : conj (fieldScale ℏ) = fieldScale ℏ := by simp [fieldScale]
  rw [hZero, smul_zero, add_zero, mate_smul_apply, hScale,
    weightedSlice_mate (fun k => by simp [positionWeight])]

theorem oneDate_momentum_amplitude_odd {ℏ : ℝ} (hℏ : 0 < ℏ) (p : Slice) :
    realMate (amplitude ℏ (0, p)) = (-1 : ℝ) • amplitude ℏ (0, p) := by
  rw [amplitude_eq_weighted hℏ]
  have hZero : weightedSlice positionWeight 0 = 0 := by ext k i; simp [weightedSlice, fourierSlice_zero]
  have hScale : conj (fieldScale ℏ) = fieldScale ℏ := by simp [fieldScale]
  rw [hZero, zero_add, mate_smul_apply, hScale, mate_smul_apply, Complex.conj_I,
    weightedSlice_mate (fun k => by simp [momentumWeight, positionWeight])]
  simp only [neg_smul, smul_neg, one_smul]

/-- The mixed pairing on the retained collar has the original identity
Gram for the odd `-I/2` and even unit phases of orthonormal modes. -/
theorem oneDate_retainedCollar_canonicalGram {ι : Type} [Fintype ι]
    {b K l u r R ℓ : ℝ} (G : OneDateMarkedCollarProjection b K l u r R)
    (hK : 0 < K) (hℓ : 0 < ℓ) (hl : 0 < l) (hu : 0 ≤ u)
    (v : ι → retained G.basis G.keep) (hO : Orthonormal ℂ v) :
    let f := fun i => gatedCollarMomentum (l/2) (2*u) (l^2/2) K ℓ (G.lift (v i))
    workingGram (fun i => (-(Complex.I / 2)) • f i) f = 1 := by
  classical
  intro f
  have hEq (i : ι) : f i =ᵐ[volume] physicalAmp ℓ (v i) :=
    oneDate_retainedCollar_momentum_ae G hK hℓ hl hu (v i)
  have hPair (i j : ι) : pairAmp (f i) (f j) = ⟪v i, v j⟫_ℂ := by
    rw [realFrame_pair_congr (hEq i) (hEq j), physicalAmp_pair hℓ]
    rfl
  ext i j
  rw [workingGram, pair_smul_left, hPair, (orthonormal_iff_ite.mp hO i j), Matrix.one_apply]
  split_ifs <;> norm_num [Complex.mul_im, Complex.div_im]

end QG.Scalar.Laboratory
