import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleIntegrability

/-! The momentum coefficient of the canonical odd quadrupole at its Cauchy mark. -/

noncomputable section
open Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private fourierFactor dipole_mark_characteristic_eq from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private annular_screen_everywhere from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private oddQuadraticScreen quadrupoleMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical

/-- Complex Frobenius contraction of the free canonical position density,
including its Fourier normalization and the unchanged marked time. -/
def oddQuadrupolePhysicalWeight (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) (z : Amp) (k : Space3) : ℂ :=
  (fourierFactor : ℂ) * scalarDipoleMarkCharacteristic k (-T) *
    ((Real.sqrt (c.hbar * ‖k‖) / (Real.sqrt 2 * ‖k‖) : ℝ) : ℂ) *
    (∑ a : Axis, ∑ b : Axis, z k (tt a b) *
      (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k) a b : ℂ))

/-- Both real matrix coordinates of a smooth annular amplitude satisfy
the pointwise TT conditions, including at every momentum in its support. -/
theorem annularTensorParts_screen {z : Amp} (hz : Annular z) (k : Space3) :
    let X := Matrix.of fun a b => (z k (tt a b)).re
    let Y := Matrix.of fun a b => (z k (tt a b)).im
    (X.IsSymm ∧ X.trace = 0 ∧ X *ᵥ k.ofLp = 0) ∧
      (Y.IsSymm ∧ Y.trace = 0 ∧ Y *ᵥ k.ofLp = 0) := by
  obtain ⟨hs,ht,hn⟩ := annular_screen_everywhere hz k
  have hRow (a : Axis) : ∑ i, (k i : ℂ) * z k (tt a i) = 0 := by
    rw [← hn a]
    exact Finset.sum_congr rfl fun i _ => congrArg ((k i : ℂ) * ·) (hs a i)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · ext a b
    exact congrArg Complex.re (hs b a)
  · simpa only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum, Complex.zero_re]
      using congrArg Complex.re ht
  · ext a
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Pi.zero_apply,
      zero_mul, sub_zero, mul_comm] using congrArg Complex.re (hRow a)
  · ext a b
    exact congrArg Complex.im (hs b a)
  · simpa only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.im_sum, Complex.zero_im]
      using congrArg Complex.im ht
  · ext a
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, Pi.zero_apply,
      zero_mul, zero_add, mul_comm] using congrArg Complex.im (hRow a)

/-- The physical complex coefficient is the sum of the two marked plane
weights on the real and imaginary TT matrices of the same amplitude. -/
theorem oddQuadrupolePhysicalWeight_eq_plane_weights (c : Constants) (H : Harmonics)
    (j : Fin 5) (T : ℝ) (z : Amp) (k : Space3) :
    let X := fun p => Matrix.of fun a b => (z p (tt a b)).re
    let Y := fun p => Matrix.of fun a b => (z p (tt a b)).im
    let m := fun p : Space3 => (fourierFactor : ℂ) *
      ((Real.sqrt (c.hbar * ‖p‖) / (Real.sqrt 2 * ‖p‖) : ℝ) : ℂ)
    oddQuadrupolePhysicalWeight c H j T z k =
      oddQuadrupoleMarkedWeight H j X T m k +
        oddQuadrupoleMarkedWeight H j Y T (fun p => Complex.I * m p) k := by
  intro X Y m
  let S := tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)
  have hSum : (∑ a : Axis, ∑ b : Axis, z k (tt a b) * (S a b : ℂ)) =
      (dot3 (X k) S : ℂ) + Complex.I * (dot3 (Y k) S : ℂ) := by
    simp only [dot3, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change z k (tt a b) * (S a b : ℂ) =
      ((z k (tt a b)).re : ℂ) * (S a b : ℂ) +
        Complex.I * (((z k (tt a b)).im : ℂ) * (S a b : ℂ))
    calc
      _ = (((z k (tt a b)).re : ℂ) + ((z k (tt a b)).im : ℂ) * Complex.I) *
          (S a b : ℂ) := by rw [Complex.re_add_im]
      _ = _ := by ring
  unfold oddQuadrupolePhysicalWeight oddQuadrupoleMarkedWeight
  change (fourierFactor : ℂ) * scalarDipoleMarkCharacteristic k (-T) * _ *
    (∑ a : Axis, ∑ b : Axis, z k (tt a b) * (S a b : ℂ)) = _
  rw [hSum]
  dsimp only [m, S]
  ring

private theorem oddQuadrupolePhysicalWeight_zero (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) (z : Amp) {k : Space3} (hk : z k = 0) :
    oddQuadrupolePhysicalWeight c H j T z k = 0 := by
  simp [oddQuadrupolePhysicalWeight, hk]

private theorem oddQuadrupoleHarmonic_contDiffAt {n : WithTop ℕ∞} (H : Harmonics) (j : Fin 5)
    {k : Space3} (hk : k ≠ 0) (a b : Axis) :
    ContDiffAt ℝ n (fun x : Space3 => tensorHarmonic H (oddQuadrupoleMode j) x a b) k := by
  have hn : ContDiffAt ℝ n (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
  have hc (a : Axis) : ContDiffAt ℝ n (fun x : Space3 => x a) k :=
    contDiffAt_piLp_apply 2
  have hp (a b : Axis) : ContDiffAt ℝ n (fun x : Space3 => Project x a b) k :=
    contDiffAt_const.sub (((hc a).mul (hc b)).div (hn.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)))
  have hx (a b : Axis) : ContDiffAt ℝ n (fun x : Space3 => crossMatrix x a b) k := by
    fin_cases a <;> fin_cases b <;> first | exact contDiffAt_const | exact hc _ | exact (hc _).neg
  let A := (2 : ℝ) • quadrupoleMatrix H j
  have hPA (a b : Axis) : ContDiffAt ℝ n (fun x : Space3 => (Project x * A) a b) k := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun i _ => (hp a i).mul contDiffAt_const
  have hTT (a b : Axis) : ContDiffAt ℝ n (fun x : Space3 => TTproject x A a b) k := by
    simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    apply ContDiffAt.sub
    · simp only [Matrix.mul_apply] at ⊢
      exact ContDiffAt.sum fun i _ => (hPA a i).mul (hp i b)
    · have htr : ContDiffAt ℝ n (fun x : Space3 => (Project x * A).trace) k := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact ContDiffAt.sum fun i _ => hPA i i
      exact (htr.div_const 2).mul (hp a b)
  have hE (a b : Axis) : ContDiffAt ℝ n (fun x : Space3 => (crossMatrix x * TTproject x A) a b) k := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun i _ => (hx a i).mul (hTT i b)
  simp only [oddQuadrupole_tensorHarmonic_eq, oddQuadraticScreen, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  exact contDiffAt_const.mul (contDiffAt_const.mul ((hE a b).add (hE b a)))

private theorem oddQuadrupolePhysicalWeight_contDiffAt_nonzero (c : Constants) (H : Harmonics)
    (j : Fin 5) (T : ℝ) {z : Amp} (hz : Annular z) {k : Space3} (hk : k ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (oddQuadrupolePhysicalWeight c H j T z) k := by
  have hn : ContDiffAt ℝ n (fun x : Space3 => ‖x‖) k := contDiffAt_norm ℝ hk
  have hρ : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hDir : ContDiffAt ℝ n (fun x : Space3 => ‖x‖⁻¹ • x) k :=
    (hn.inv hρ).smul contDiffAt_id
  have hDir₀ : ‖k‖⁻¹ • k ≠ 0 := smul_ne_zero (inv_ne_zero hρ) hk
  have hH (a b : Axis) : ContDiffAt ℝ n (fun x : Space3 =>
      (tensorHarmonic H (oddQuadrupoleMode j) (‖x‖⁻¹ • x) a b : ℂ)) k := by
    have h : ContDiffAt ℝ n (fun x : Space3 => tensorHarmonic H (oddQuadrupoleMode j)
        (‖x‖⁻¹ • x) a b) k :=
      ContDiffAt.comp (f := fun x : Space3 => ‖x‖⁻¹ • x) k
        (oddQuadrupoleHarmonic_contDiffAt H j hDir₀ a b) hDir
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp k h
  have hP : ContDiffAt ℝ n (fun x : Space3 => scalarDipoleMarkCharacteristic x (-T)) k := by
    simp_rw [dipole_mark_characteristic_eq, cis]
    exact contDiffAt_const.mul ((contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp k (hn.mul contDiffAt_const))).cexp)
  have hQ : ContDiffAt ℝ n (fun x : Space3 =>
      ((Real.sqrt (c.hbar * ‖x‖) / (Real.sqrt 2 * ‖x‖) : ℝ) : ℂ)) k := by
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp k
      (((contDiffAt_const.mul hn).sqrt (mul_ne_zero c.quantum.ne' hρ)).div
        (contDiffAt_const.mul hn) (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hρ))
  unfold oddQuadrupolePhysicalWeight
  exact ((contDiffAt_const.mul hP).mul hQ).mul <|
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ((hz.2.1 (tt a b) n).contDiffAt).mul (hH a b)

/-- Every canonical annular probe gives a smooth weight supported in its
original positive compact annulus. -/
theorem oddQuadrupolePhysicalWeight_annular (c : Constants) (H : Harmonics) (j : Fin 5)
    (T : ℝ) {z : Amp} (hz : Annular z) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ ContDiff ℝ ∞ (oddQuadrupolePhysicalWeight c H j T z) ∧
      ∀ k ∉ momentumAnnulus s t, oddQuadrupolePhysicalWeight c H j T z k = 0 := by
  obtain ⟨s,t,hs,hst,hz₀⟩ := hz.2.2
  refine ⟨s,t,hs,hst,?_,fun k hk => oddQuadrupolePhysicalWeight_zero c H j T z (hz₀ k hk)⟩
  rw [contDiff_infty]
  intro n
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Space3) hs] with x hx
    apply oddQuadrupolePhysicalWeight_zero c H j T z
    have hlt : ‖x‖ < s := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact hz₀ x fun hx' => hlt.not_ge hx'.1
  · exact oddQuadrupolePhysicalWeight_contDiffAt_nonzero c H j T hz hk n

/-- One annulus of the physical probe supplies absolute flux integrability
uniformly in the choice of continuous exterior-zero ray test. -/
theorem oddQuadrupolePhysicalAnnularFlux_integrable (c : Constants) (H : Harmonics)
    (j : Fin 5) (T : ℝ) {z : Amp} (hz : Annular z) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ ∀ {g : ℝ → ℝ}, Continuous g →
      ∀ {a b : ℝ}, 0 < a → (∀ r ≥ b, g r = 0) →
      IntegrableOn (fun r => ((∫ k in momentumAnnulus s t,
        oddQuadrupolePhysicalWeight c H j T z k * oddQuadrupoleRaySlope k r) *
        (tensorT g r : ℂ)).re) (Ioi a) := by
  obtain ⟨s,t,hs,hst,hw,hSupp⟩ := oddQuadrupolePhysicalWeight_annular c H j T hz
  refine ⟨s,t,hs,hst,?_⟩
  intro g hg a b ha hb
  exact oddQuadrupoleAnnularFlux_integrable hs hst hw hSupp hg ha hb

end QG.Scalar.Laboratory
