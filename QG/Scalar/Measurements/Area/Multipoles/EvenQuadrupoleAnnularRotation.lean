import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePhysicalWeight

/-! Momentum screen rotation preserves the canonical annular test class. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private project_as_rank_one project_transpose trace_mul_crossMatrix_eq_zero
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private polarQuadrupole_tensorHarmonic_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane
open private fourierFactor from QG.Scalar.Measurements.Area.Modular.AreaFlux

/-- Rotate the TT part about its own momentum direction. The scalar
coordinate is zero since curvature duality acts on the free TT field. -/
def rotateTensorAmplitude (z : Amp) (k : Space3) : Fibre :=
  Sum.elim (fun ab : Axis × Axis => ∑ i : Axis,
    (crossMatrix (‖k‖⁻¹ • k) ab.1 i : ℂ) * z k (tt i ab.2)) (fun _ => 0)

theorem rotateTensorAmplitude_zero {z : Amp} {k : Space3} (hk : z k = 0) :
    rotateTensorAmplitude z k = 0 := by
  funext a
  cases a <;> simp [rotateTensorAmplitude, hk]

private theorem ttproject_eq_of_transverse (m : Space3) (hm : ‖m‖ = 1) {A : Mat3}
    (hAS : Aᵀ = A) (hAT : A.trace = 0) (hAN : A *ᵥ m.ofLp = 0) :
    TTproject m A = A := by
  have hR : A * Project m = A := by
    rw [project_as_rank_one m hm, mul_sub, mul_one, mul_vecMulVec, hAN, zero_vecMulVec, sub_zero]
  have hL : Project m * A = A := by
    simpa only [transpose_mul, hAS, project_transpose m hm] using congrArg Matrix.transpose hR
  simp only [TTproject, hL, hR, hAT, zero_div, zero_smul, sub_zero]

private theorem rotate_matrix_screen {k : Space3} (hk : k ≠ 0) {A : Mat3}
    (hAS : Aᵀ = A) (hAT : A.trace = 0) (hAN : A *ᵥ k.ofLp = 0) :
    let B := crossMatrix (‖k‖⁻¹ • k) * A
    Bᵀ = B ∧ B.trace = 0 ∧ B *ᵥ k.ofLp = 0 := by
  intro B
  let m := ‖k‖⁻¹ • k
  have hm : ‖m‖ = 1 := by
    dsimp [m]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  have hAM : A *ᵥ m.ofLp = 0 := by
    change A *ᵥ (‖k‖⁻¹ • k.ofLp) = 0
    rw [Matrix.mulVec_smul, hAN, smul_zero]
  have hFix := ttproject_eq_of_transverse m hm hAS hAT hAM
  refine ⟨?_, ?_, ?_⟩
  · change (crossMatrix m * A)ᵀ = crossMatrix m * A
    rw [← hFix]
    exact crossMatrix_ttproject_symm m hm A hAS
  · change (crossMatrix m * A).trace = 0
    rw [Matrix.trace_mul_comm]
    exact trace_mul_crossMatrix_eq_zero m A hAS
  · change (crossMatrix m * A) *ᵥ k.ofLp = 0
    rw [← Matrix.mulVec_mulVec, hAN, Matrix.mulVec_zero]

private theorem rotateTensorAmplitude_screen {z : Amp} (hz : Annular z) (k : Space3) :
    Screen k (rotateTensorAmplitude z k) := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨a,b,ha,_,hSupp⟩ := hz.2.2
    rw [rotateTensorAmplitude_zero (hSupp 0 (by simp [ha.not_ge]))]
    simp [Screen]
  let m := ‖k‖⁻¹ • k
  let R := Matrix.of (fun i j => (z k (tt i j)).re)
  let I := Matrix.of (fun i j => (z k (tt i j)).im)
  let PR := crossMatrix m * R
  let PI := crossMatrix m * I
  obtain ⟨⟨hRS,hRT,hRN⟩,⟨hIS,hIT,hIN⟩⟩ := annularTensorParts_screen hz k
  obtain ⟨hRS',hRT',hRN'⟩ := rotate_matrix_screen hk hRS.eq hRT hRN
  obtain ⟨hIS',hIT',hIN'⟩ := rotate_matrix_screen hk hIS.eq hIT hIN
  change PRᵀ = PR at hRS'
  change PIᵀ = PI at hIS'
  have hRe (a b : Axis) : (rotateTensorAmplitude z k (tt a b)).re = PR a b := by
    simp [rotateTensorAmplitude, tt, PR, m, R, Matrix.mul_apply, Complex.mul_re, Complex.re_sum]
  have hIm (a b : Axis) : (rotateTensorAmplitude z k (tt a b)).im = PI a b := by
    simp [rotateTensorAmplitude, tt, PI, m, I, Matrix.mul_apply, Complex.mul_im, Complex.im_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    apply Complex.ext
    · rw [hRe, hRe]
      exact congrArg (fun A : Mat3 => A b a) hRS'
    · rw [hIm, hIm]
      exact congrArg (fun A : Mat3 => A b a) hIS'
  · apply Complex.ext
    · simpa only [Complex.re_sum, hRe, Complex.zero_re, Matrix.trace, Matrix.diag] using hRT'
    · simpa only [Complex.im_sum, hIm, Complex.zero_im, Matrix.trace, Matrix.diag] using hIT'
  · intro b
    apply Complex.ext
    · have h (a : Axis) : PR a b = PR b a := congrArg (fun A : Mat3 => A b a) hRS'
      simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hRe, zero_mul, sub_zero, Complex.zero_re, h, mul_comm, Matrix.mulVec, dotProduct,
        Pi.zero_apply] using congrFun hRN' b
    · have h (a : Axis) : PI a b = PI b a := congrArg (fun A : Mat3 => A b a) hIS'
      simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hIm, zero_mul, zero_add, Complex.zero_im, h, mul_comm, Matrix.mulVec, dotProduct,
        Pi.zero_apply] using congrFun hIN' b

/-- The rotation gives another legitimate annular probe, contained in
the original momentum support. -/
theorem rotateTensorAmplitude_annular {z : Amp} (hz : Annular z) :
    Annular (rotateTensorAmplitude z) := by
  obtain ⟨a,b,ha,hab,hSupp⟩ := hz.2.2
  have hZero (k : Space3) (hk : ‖k‖ ∉ Icc a b) : rotateTensorAmplitude z k = 0 :=
    rotateTensorAmplitude_zero (hSupp k hk)
  have hSmooth (i : Component) (m : ℕ) : ContDiff ℝ m (fun k => rotateTensorAmplitude z k i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with x hx
      have hlt : ‖x‖ < a := by simpa using hx
      simp only [hZero x (fun h => hlt.not_ge h.1), Pi.zero_apply]
    · rcases i with ⟨i,j⟩ | ⟨⟩
      · have hρ : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
        have hDir : ContDiffAt ℝ m (fun x : Space3 => ‖x‖⁻¹ • x) k :=
          ((contDiffAt_norm ℝ hk).inv hρ).smul contDiffAt_id
        have hEntry (l : Axis) : ContDiffAt ℝ m (fun x : Space3 =>
            crossMatrix (‖x‖⁻¹ • x) i l) k := by
          have hc (s : Axis) : ContDiffAt ℝ m (fun x : Space3 => (‖x‖⁻¹ • x) s) k :=
            (EuclideanSpace.proj (𝕜 := ℝ) s).contDiff.contDiffAt.comp k hDir
          fin_cases i <;> fin_cases l <;> first | exact contDiffAt_const | exact hc _ | exact (hc _).neg
        change ContDiffAt ℝ m (fun x => ∑ l : Axis,
          (crossMatrix (‖x‖⁻¹ • x) i l : ℂ) * z x (tt l j)) k
        exact ContDiffAt.sum fun l _ => (Complex.ofRealCLM.contDiff.contDiffAt.comp k
          (hEntry l)).mul (hz.2.1 (tt l j) m).contDiffAt
      · exact contDiffAt_const
  refine ⟨⟨?_, ae_of_all _ (rotateTensorAmplitude_screen hz)⟩, hSmooth, a,b,ha,hab,hZero⟩
  intro i
  apply (hSmooth i 0).continuous.memLp_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
  intro k hk
  have hlt : b < ‖k‖ := lt_of_not_ge fun hb => hk (mem_closedBall_zero_iff.mpr hb)
  rw [hZero k (fun h => hlt.not_ge h.2), Pi.zero_apply]

/-- The marked polar Fourier coefficient has the same normalization as
the odd coefficient, with the polar screen at the momentum direction. -/
def polarQuadrupolePhysicalWeight (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) (z : Amp) (k : Space3) : ℂ :=
  (fourierFactor : ℂ) * scalarDipoleMarkCharacteristic k (-T) *
    ((Real.sqrt (c.hbar * ‖k‖) / (Real.sqrt 2 * ‖k‖) : ℝ) : ℂ) *
    (∑ a : Axis, ∑ b : Axis, z k (tt a b) *
      (tensorHarmonic H (polarQuadrupoleMode j) (‖k‖⁻¹ • k) a b : ℂ))

/-- The positively rotated odd coefficient is exactly the unrotated
polar coefficient, including its complex phase at the original mark. -/
theorem oddQuadrupolePhysicalWeight_rotate_eq_polar (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) (z : Amp) (k : Space3) :
    oddQuadrupolePhysicalWeight c H j T (rotateTensorAmplitude z) k =
      polarQuadrupolePhysicalWeight c H j T z k := by
  by_cases hk : k = 0
  · subst k
    simp [oddQuadrupolePhysicalWeight, polarQuadrupolePhysicalWeight]
  let m := ‖k‖⁻¹ • k
  let C := crossMatrix m
  let O := tensorHarmonic H (oddQuadrupoleMode j) m
  let S := tensorHarmonic H (polarQuadrupoleMode j) m
  have hm : ‖m‖ = 1 := by
    dsimp [m]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  have hO : Cᵀ * O = S := by
    rw [show O = C * S from oddQuadrupole_tensorHarmonic_eq_rotate_polar H j m hm,
      ← Matrix.mul_assoc, show Cᵀ * C = Project m from crossMatrix_transpose_mul m hm]
    dsimp only [S]
    rw [polarQuadrupole_tensorHarmonic_eq, Matrix.mul_smul, project_mul_ttproject m hm]
  unfold oddQuadrupolePhysicalWeight polarQuadrupolePhysicalWeight
  congr 1
  change (∑ a : Axis, ∑ b : Axis, (∑ i : Axis, (C a i : ℂ) * z k (tt i b)) *
    (O a b : ℂ)) = ∑ i : Axis, ∑ b : Axis, z k (tt i b) * (S i b : ℂ)
  calc
    _ = ∑ a : Axis, ∑ b : Axis, ∑ i : Axis, z k (tt i b) *
        ((C a i : ℂ) * (O a b : ℂ)) := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Axis, ∑ b : Axis, ∑ a : Axis, z k (tt i b) *
        ((C a i : ℂ) * (O a b : ℂ)) := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ b : Axis, ∑ i : Axis, ∑ a : Axis, z k (tt i b) *
            ((C a i : ℂ) * (O a b : ℂ)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
      push_cast [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      exact congrArg (fun M : Mat3 => z k (tt i b) * (M i b : ℂ)) hO


end QG.Scalar.Laboratory
