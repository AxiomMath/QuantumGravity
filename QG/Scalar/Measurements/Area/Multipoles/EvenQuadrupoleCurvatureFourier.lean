import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleCurvature
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalSymbol
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAnnularRotation

/-! Equality of the two physical curvature contractions by Fourier rotation. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open private positionDensity positionDensity_cutoff flightPhase flightPhase_continuous
  freeMetricEntry freeMetricEntry_symm from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private fourierFactor annular_screen_everywhere integrable_of_support_ball from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private flightIntegral flightDerivativeDensity from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFourierJets
open private opticalSymbol from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalSymbol
open private polarQuadrupole_screen_properties from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMatchedScreen
open private oddQuadrupole_screenTangential from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen

private def markedTensorDensity (c : Constants) (z : Amp) (p : Four) (k : Space3) : Mat3 :=
  Matrix.of fun i l => (cis (flightPhase k p) * positionDensity c z (tt i l) k).re

private theorem markedTensorDensity_integrable (c : Constants) {z : Amp} (hz : Annular z)
    (p : Four) (i l : Axis) {f : Space3 → ℝ} (hf : Continuous f) :
    Integrable (fun k => f k * markedTensorDensity c z p k i l) := by
  obtain ⟨hZ,b,_,hSupp⟩ := positionDensity_cutoff c hz (tt i l)
  have hPhase : Continuous (fun k : Space3 => cis (flightPhase k p)) := by
    unfold cis
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (flightPhase_continuous.clm_apply continuous_const))).cexp
  apply Continuous.integrable_of_hasCompactSupport
  · exact hf.mul (Complex.continuous_re.comp (hPhase.mul hZ))
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
    intro k hk
    simp [markedTensorDensity, hSupp k (by simpa using hk)]

private theorem freeMetricEntry_second_fderiv_realIntegral (c : Constants) {z : Amp} (hz : Annular z)
    (i l : Axis) (p V W : Four) :
    fderiv ℝ (fun q => fderiv ℝ (fun x => freeMetricEntry c z x i l) q V) p W =
      -(c.kappa * fourierFactor) *
        ∫ k, (flightPhase k V * flightPhase k W) * markedTensorDensity c z p k i l := by
  rw [freeMetricEntry_second_fderiv c hz]
  obtain ⟨hZ,b,_,hSupp⟩ := positionDensity_cutoff c hz (tt i l)
  let g (k : Space3) := cis (flightPhase k p) *
    flightDerivativeDensity W (flightDerivativeDensity V (positionDensity c z (tt i l))) k
  have hP (D : Four) : Continuous (fun k => flightPhase k D) :=
    flightPhase_continuous.clm_apply continuous_const
  have hC (D : Four) : Continuous (fun k => Complex.I * (flightPhase k D : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (hP D))
  have hPhase : Continuous (fun k : Space3 => cis (flightPhase k p)) := by
    unfold cis
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (hP p))).cexp
  have hG : Integrable g :=
    integrable_of_support_ball (b := b) (hPhase.mul ((hC W).mul ((hC V).mul hZ))) fun k hk =>
      by simp [g, flightDerivativeDensity, hSupp k hk]
  change c.kappa * fourierFactor * Complex.reCLM (∫ k, g k) = _
  rw [← Complex.reCLM.integral_comp_comm hG, neg_mul, ← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  have he : g k = (-(flightPhase k V * flightPhase k W) : ℝ) *
      (cis (flightPhase k p) * positionDensity c z (tt i l) k) := by
    push_cast
    simp only [g, flightDerivativeDensity]
    linear_combination Complex.I_sq * ((flightPhase k V : ℂ) * (flightPhase k W : ℂ) *
      (cis (flightPhase k p) * positionDensity c z (tt i l) k))
  dsimp only
  rw [he]
  simp [markedTensorDensity, Complex.mul_re]

private theorem flightPhase_spatial (k : Space3) (i : Axis) : flightPhase k (unit4 i.succ) = k i := by
  change ⟪k,axis i⟫_ℝ - ‖k‖ * 0 = _
  simp [axis, EuclideanSpace.inner_single_right]

private theorem markedTensorDensity_transverse (c : Constants) {z : Amp} (hz : Annular z)
    (p : Four) (k : Space3) :
    (fun i => k i) ᵥ* markedTensorDensity c z p k = 0 := by
  obtain ⟨_,_,hTrans⟩ := annular_screen_everywhere hz k
  let w : ℂ := cis (flightPhase k p) *
    ((Real.sqrt (c.hbar * ‖k‖) / (Real.sqrt 2 * ‖k‖) : ℝ) : ℂ)
  have he (i l : Axis) : markedTensorDensity c z p k i l = (w * z k (tt i l)).re := by
    unfold markedTensorDensity w positionDensity toEnergy weightedAmp
    simp only [Matrix.of_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  funext l
  unfold Matrix.vecMul dotProduct
  simp_rw [he]
  have h := congrArg Complex.re (congrArg (w * ·) (hTrans l))
  simpa only [Finset.mul_sum, Complex.re_sum, mul_assoc, mul_left_comm w,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_zero, Complex.zero_re, Pi.zero_apply] using h

private theorem markedTensorDensity_rotate (c : Constants) (z : Amp) (p : Four) (k : Space3) :
    markedTensorDensity c (rotateTensorAmplitude z) p k =
      crossMatrix (‖k‖⁻¹ • k) * markedTensorDensity c z p k := by
  let w : ℂ := cis (flightPhase k p) *
    ((Real.sqrt (c.hbar * ‖k‖) / (Real.sqrt 2 * ‖k‖) : ℝ) : ℂ)
  have he (y : Amp) (i l : Axis) : markedTensorDensity c y p k i l = (w * y k (tt i l)).re := by
    unfold markedTensorDensity w positionDensity toEnergy weightedAmp
    simp only [Matrix.of_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  ext i l
  rw [Matrix.mul_apply, he]
  change (w * ∑ a : Axis, (crossMatrix (‖k‖⁻¹ • k) i a : ℂ) * z k (tt a l)).re = _
  simp_rw [Finset.mul_sum, Complex.re_sum, ← mul_assoc, mul_comm w,
    mul_assoc, he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The optical curvature of an annular TT probe has its exact Fourier
matrix symbol, with the free metric factor and spacetime phase retained. -/
theorem screenOpticalCurvature_eq_fourier (c : Constants) {z : Amp} (hz : Annular z)
    (p : Four) (n : Space3) {S : Mat3} (hS : Sᵀ = S) :
    screenOpticalCurvature c z p (-1,n) n S =
      -(c.kappa * fourierFactor) *
        ∫ k, dot3 S (opticalSymbol n k * markedTensorDensity c z p k * (opticalSymbol n k)ᵀ) := by
  let ω (k : Space3) := flightPhase k (-1,n)
  let Z := markedTensorDensity c z p
  let h := fun i l x => freeMetricEntry c z x i l
  have hω : Continuous ω := flightPhase_continuous.clm_apply continuous_const
  have hk (i : Axis) : Continuous (fun k : Space3 => k i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hZSym (k : Space3) (i l : Axis) : Z k i l = Z k l i := by
    obtain ⟨hSym,_,_⟩ := annular_screen_everywhere hz k
    simp [Z, markedTensorDensity, positionDensity, toEnergy, weightedAmp, hSym i l]
  have hCross (k : Space3) :
      (∑ i : Axis, ∑ l : Axis, S i l * (ω k * k l * (∑ b : Axis, Z k i b * n b))) =
        ∑ i : Axis, ∑ l : Axis, S i l * (ω k * k i * (∑ b : Axis, n b * Z k b l)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [show S l i = S i l from congrFun (congrFun hS i) l]
    congr 2
    exact Finset.sum_congr rfl fun b _ => by rw [hZSym k l b, mul_comm]
  have he (k : Space3) : dot3 S (opticalSymbol n k * Z k * (opticalSymbol n k)ᵀ) =
      ∑ i : Axis, ∑ l : Axis, S i l *
        (ω k^2 * Z k i l - 2 * ∑ j : Axis, n j * (ω k * k i * Z k l j) +
          ∑ a : Axis, ∑ b : Axis, n a * n b * (k i * k l * Z k a b)) := by
    unfold dot3
    simp_rw [opticalSymbol_contraction_entry]
    change (∑ i : Axis, ∑ l : Axis, S i l *
      (ω k^2 * Z k i l - ω k * k i * (∑ a : Axis, n a * Z k a l) -
        ω k * k l * (∑ b : Axis, Z k i b * n b) +
        k i * k l * (∑ a : Axis, ∑ b : Axis, n a * Z k a b * n b))) = _
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hCross k]
    have hMix (i l : Axis) :
        ω k * k i * (∑ j : Axis, n j * Z k j l) =
          ∑ j : Axis, n j * (ω k * k i * Z k l j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hZSym k j l]; ring
    have hDouble (i l : Axis) :
        k i * k l * (∑ a : Axis, ∑ b : Axis, n a * Z k a b * n b) =
          ∑ a : Axis, ∑ b : Axis, n a * n b * (k i * k l * Z k a b) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hMix, hDouble, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
    ring
  let T₁ (i l : Axis) (k : Space3) := ω k^2 * Z k i l
  let T₂ (i l j : Axis) (k : Space3) := ω k * k i * Z k l j
  let T₃ (i l a b : Axis) (k : Space3) := k i * k l * Z k a b
  let V (i l : Axis) (k : Space3) := T₁ i l k -
    2 * (∑ j : Axis, n j * T₂ i l j k) +
    (∑ a : Axis, ∑ b : Axis, n a * n b * T₃ i l a b k)
  have hT₁ (i l : Axis) : Integrable (T₁ i l) := markedTensorDensity_integrable c hz p i l (hω.pow 2)
  have hT₂ (i l j : Axis) : Integrable (T₂ i l j) := markedTensorDensity_integrable c hz p l j (hω.mul (hk i))
  have hT₃ (i l a b : Axis) : Integrable (T₃ i l a b) :=
    markedTensorDensity_integrable c hz p a b ((hk i).mul (hk l))
  have hB (i l : Axis) : Integrable (fun k => ∑ j : Axis, n j * T₂ i l j k) :=
    integrable_finsetSum _ fun j _ => (hT₂ i l j).const_mul (n j)
  have hQ (i l : Axis) : Integrable (fun k => ∑ a : Axis, ∑ b : Axis, n a * n b * T₃ i l a b k) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hT₃ i l a b).const_mul _
  have hV (i l : Axis) : Integrable (V i l) :=
    ((hT₁ i l).sub ((hB i l).const_mul 2)).add (hQ i l)
  have hVi (i l : Axis) : ∫ k, V i l k =
      (∫ k, T₁ i l k) - 2 * (∑ j : Axis, n j * ∫ k, T₂ i l j k) +
        ∑ a : Axis, ∑ b : Axis, n a * n b * ∫ k, T₃ i l a b k := by
    let B (k : Space3) := ∑ j : Axis, n j * T₂ i l j k
    let Q (k : Space3) := ∑ a : Axis, ∑ b : Axis, n a * n b * T₃ i l a b k
    have hBI : ∫ k, B k = ∑ j : Axis, n j * ∫ k, T₂ i l j k := by
      unfold B
      rw [integral_finsetSum _ (fun j _ => (hT₂ i l j).const_mul (n j))]
      simp_rw [integral_const_mul]
    have hQI : ∫ k, Q k = ∑ a : Axis, ∑ b : Axis, n a * n b * ∫ k, T₃ i l a b k := by
      unfold Q
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
        (hT₃ i l a b).const_mul (n a * n b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ (fun b _ => (hT₃ i l a b).const_mul (n a * n b))]
      simp_rw [integral_const_mul]
    have hVform : V i l = (T₁ i l - (fun k => 2 * B k)) + Q := rfl
    rw [hVform, integral_add' ((hT₁ i l).sub ((hB i l).const_mul 2)) (hQ i l),
      integral_sub' (hT₁ i l) ((hB i l).const_mul 2), integral_const_mul, hBI, hQI]
  have hJ : (∫ k, dot3 S (opticalSymbol n k * Z k * (opticalSymbol n k)ᵀ)) =
      ∫ k, ∑ i : Axis, ∑ l : Axis, S i l * V i l k :=
    integral_congr_ae (ae_of_all _ he)
  change _ = -(c.kappa * fourierFactor) * (∫ k, dot3 S (opticalSymbol n k * Z k * (opticalSymbol n k)ᵀ))
  rw [hJ]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ => (hV i l).const_mul (S i l))]
  have hInner (i : Axis) : ∫ k, ∑ l : Axis, S i l * V i l k = ∑ l : Axis, S i l * ∫ k, V i l k := by
    rw [integral_finsetSum _ (fun l _ => (hV i l).const_mul (S i l))]
    simp_rw [integral_const_mul]
  simp_rw [hInner, hVi, Finset.mul_sum]
  unfold screenOpticalCurvature d4
  simp_rw [freeMetricEntry_second_fderiv_realIntegral c hz, flightPhase_spatial]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [T₁, T₂, T₃, ω, pow_two, Z, Finset.mul_sum]
  have hSwapIntegrals (a b : Axis) :
      (∫ k : Space3, k l * k i * markedTensorDensity c z p k a b) =
        ∫ k : Space3, k i * k l * markedTensorDensity c z p k a b := by
    exact integral_congr_ae (ae_of_all _ fun k => congrArg
      (fun u : ℝ => u * markedTensorDensity c z p k a b) (mul_comm (k l) (k i)))
  simp_rw [hSwapIntegrals, mul_left_comm (n _) (-(c.kappa * fourierFactor)),
    ← Finset.mul_sum]
  ring_nf
  have hFactor :
      (∑ a : Axis, ∑ b : Axis, -(c.kappa * fourierFactor * n a * n b *
        ∫ k : Space3, k i * k l * markedTensorDensity c z p k a b)) =
        -(c.kappa * fourierFactor) * ∑ a : Axis, ∑ b : Axis, n a * n b *
          ∫ k : Space3, k i * k l * markedTensorDensity c z p k a b := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hFactor]
  ring

/-- Physical optical curvature on the original polar probe equals the
curvature of the rotated odd probe at the same spacetime point. -/
theorem polarQuadrupole_screenOpticalCurvature_eq_rotated (c : Constants) (H : Harmonics)
    (j : Fin 5) {z : Amp} (hz : Annular z) (p : Four) {n : Space3} (hn : ‖n‖ = 1) :
    screenOpticalCurvature c z p (-1,n) n (tensorHarmonic H (polarQuadrupoleMode j) n) =
      screenOpticalCurvature c (rotateTensorAmplitude z) p (-1,n) n
        (tensorHarmonic H (oddQuadrupoleMode j) n) := by
  have hP := (polarQuadrupole_screen_properties H j hn).1
  have hO := (oddQuadrupole_screenTangential H j hn).1
  rw [screenOpticalCurvature_eq_fourier c hz p n hP,
    screenOpticalCurvature_eq_fourier c (rotateTensorAmplitude_annular hz) p n hO]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  by_cases hk : k = 0
  · subst k
    have h : opticalSymbol n 0 = 0 := by
      ext i l
      simp [opticalSymbol, flightPhase, vecMulVec_apply]
    simp [h, dot3]
  · rw [markedTensorDensity_rotate]
    exact polarQuadrupole_opticalSymbol_eq_odd H j hn hk (markedTensorDensity_transverse c hz p k)


end QG.Scalar.Laboratory
