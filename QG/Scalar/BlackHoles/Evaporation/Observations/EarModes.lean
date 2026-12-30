import QG.Canonical.BlackHoles.ClockReadings
import QG.Boson.LegActions
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Validity of the actual scalar and two tensor hearing rows. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.BH.IdleLaw QG.Scalar.Barriers

private theorem tensorHarmonic_continuousOn (H : Harmonics) (j : ModeIndex) (i l : Axis) :
    ContinuousOn (fun n => tensorHarmonic H j n i l) {n | n ≠ 0} := by
  have hD (a b : Axis) : ContinuousOn (fun n => partialD (partialD (H.atMode j) a) b n)
      {n | n ≠ 0} :=
    (QG.Geometry.partialD_smooth (m := 0)
      (QG.Geometry.partialD_smooth (m := 1) (H.smooth j.degree j.component 2) a) b).continuous.continuousOn
  have hP (a b : Axis) : ContinuousOn (fun n : Space3 => Project n a b) {n | n ≠ 0} := by
    simp only [Project, Matrix.of_apply]
    have hn : ContinuousOn (fun n : Space3 => ‖n‖ ^ 2) {n | n ≠ 0} := by fun_prop
    exact continuousOn_const.sub (ContinuousOn.div (by fun_prop) hn
      (fun n hn => pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))
  have hT (a b : Axis) : ContinuousOn (fun n => sphereHess (H.atMode j) n a b) {n | n ≠ 0} := by
    unfold sphereHess TTproject
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.trace, Matrix.diag_apply]
    fun_prop
  have hX (a b : Axis) : ContinuousOn (fun n : Space3 => crossMatrix n a b) {n | n ≠ 0} := by
    fin_cases a <;> fin_cases b <;> simp [crossMatrix] <;> fun_prop
  by_cases hj : j.type = .polar
  · simp only [tensorHarmonic, hj, ite_true, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [tensorHarmonic, hj, ite_false, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.mul_apply, smul_eq_mul]
    fun_prop

theorem angularFiber_continuousOn (H : Harmonics) (j : ModeIndex) (a : Component) :
    ContinuousOn (fun n => angularFiber H j n a) {n | n ≠ 0} := by
  by_cases hj : j.type = .scalar <;> cases a <;> simp only [angularFiber, hj, ite_true,
    ite_false, Sum.elim_inl, Sum.elim_inr]
  · exact continuousOn_const
  · exact (H.smooth j.degree j.component 0).continuous.continuousOn
  · exact tensorHarmonic_continuousOn H j _ _
  · exact continuousOn_const

private theorem tensorHarmonic_screen (H : Harmonics) (j : ModeIndex) {n : Space3}
    (hn : ‖n‖ = 1) :
    (tensorHarmonic H j n)ᵀ = tensorHarmonic H j n ∧
    (tensorHarmonic H j n).trace = 0 ∧
    (tensorHarmonic H j n) *ᵥ (fun a => n a) = 0 := by
  let A := cartesianHessian (H.atMode j) n
  let T := TTproject n A
  let E := crossMatrix n * T
  have hA : Aᵀ = A := cartesianHessian_symm (H.smooth j.degree j.component 2) n
  have ht : Tᵀ = T := ttproject_transpose n hn A hA
  have htr : T.trace = 0 := ttproject_trace n hn A
  have hmv : T *ᵥ (fun a => n a) = 0 := ttproject_mul_normal n hn A
  have he : Eᵀ = E := crossMatrix_ttproject_symm n hn A hA
  have her : E.trace = 0 := by
    have h := trace_transpose E
    change (crossMatrix n * T)ᵀ.trace = (crossMatrix n * T).trace at h
    rw [transpose_mul, ht, crossMatrix_transpose, mul_neg, trace_neg, trace_mul_comm] at h
    linarith
  have hemv : E *ᵥ (fun a => n a) = 0 := by
    rw [show E = crossMatrix n * T from rfl, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
  let C := Real.sqrt (2 / (angular j * (angular j - 2)))
  by_cases hj : j.type = .polar
  · have hTensor : tensorHarmonic H j n = C • T := by
      simp only [tensorHarmonic, hj, ite_true]
      rfl
    rw [hTensor]
    simp [ht, htr, hmv, Matrix.smul_mulVec]
  · have hTensor : tensorHarmonic H j n = C • ((2 : ℝ)⁻¹ • (E + Eᵀ)) := by
      simp only [tensorHarmonic, hj, ite_false]
      rfl
    rw [hTensor, he]
    simp [Matrix.transpose_smul, Matrix.transpose_add, he, her, hemv, Matrix.add_mulVec,
      Matrix.smul_mulVec]

private theorem mode_compact (H : Harmonics) (j : ModeIndex) (a : Component)
    {f : Wave} (hBand : positiveBand f) :
    Continuous (fun k => mode H j f k a) ∧ HasCompactSupport (fun k => mode H j f k a) := by
  have hnorm : Continuous (fun k : Space3 => ‖k‖) := continuous_norm
  have hf := (hBand.1 0).continuous
  have hclose : IsClosed (tsupport f) := isClosed_closure
  have hkz : (0 : ℝ) ∉ tsupport f := fun h => lt_irrefl (0 : ℝ) (hBand.2.2 h)
  have hSupp : tsupport (fun k => mode H j f k a) ⊆ (fun k : Space3 => ‖k‖) ⁻¹' tsupport f := by
    apply closure_minimal _ (hclose.preimage hnorm)
    intro k hk
    by_contra hOut
    have hZero : f ‖k‖ = 0 := image_eq_zero_of_notMem_tsupport hOut
    exact hk (by simp [mode, hZero])
  obtain ⟨N, hN⟩ := hBand.2.1.isBounded.subset_closedBall 0
  refine ⟨continuous_iff_continuousAt.mpr (fun k => ?_), ?_⟩
  · by_cases h0 : k = 0
    · subst k
      apply (continuousAt_const (x := (0 : Space3)) (y := (0 : ℂ))).congr
      have hAt : ContinuousAt (fun k : Space3 => ‖k‖) (0 : Space3) := hnorm.continuousAt
      have hMem : ‖(0 : Space3)‖ ∈ (tsupport f)ᶜ := by
        rw [norm_zero]
        exact hkz
      have hZero := hAt.eventually (hclose.isOpen_compl.mem_nhds hMem)
      filter_upwards [hZero] with k hk
      simp [mode, image_eq_zero_of_notMem_tsupport hk]
    · have h1 := (hnorm.continuousAt (x := k)).inv₀ (norm_ne_zero_iff.mpr h0)
      have hn : ‖‖k‖⁻¹ • k‖ = 1 := norm_smul_inv_norm h0
      have hU : ‖k‖⁻¹ • k ∈ {n : Space3 | n ≠ 0} := by
        intro he
        rw [he, norm_zero] at hn
        norm_num at hn
      have hopen : IsOpen {n : Space3 | n ≠ 0} := isClosed_singleton.isOpen_compl
      have hDir : ContinuousAt (fun p : Space3 => ‖p‖⁻¹ • p) k :=
        h1.smul continuousAt_id
      have hFiber : ContinuousAt (fun n => angularFiber H j n a) (‖k‖⁻¹ • k) :=
        (angularFiber_continuousOn H j a).continuousAt (hopen.mem_nhds hU)
      have ht := hFiber.comp' (f := fun p : Space3 => ‖p‖⁻¹ • p) hDir
      have hnAt : ContinuousAt (fun p : Space3 => ‖p‖) k := hnorm.continuousAt
      have hForm : ContinuousAt (fun p : Space3 => f ‖p‖) k :=
        hf.continuousAt.comp' (f := fun p : Space3 => ‖p‖) hnAt
      have hDen : ContinuousAt (fun p : Space3 => (‖p‖ : ℂ)) k :=
        Complex.continuous_ofReal.continuousAt.comp' (f := fun p : Space3 => ‖p‖) hnAt
      have hAng : ContinuousAt
          (fun p : Space3 => (angularFiber H j (‖p‖⁻¹ • p) a : ℂ)) k :=
        Complex.continuous_ofReal.continuousAt.comp'
          (f := fun p : Space3 => angularFiber H j (‖p‖⁻¹ • p) a) ht
      exact (hForm.mul hAng).div hDen (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))
  · apply (isCompact_closedBall (0 : Space3) N).of_isClosed_subset isClosed_closure
    intro k hk
    have h := hN (hSupp hk)
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg k)] using h

/-- A positive compact radial wave gives a genuine canonical Fock
amplitude on each of the scalar, odd and polar angular rows. -/
theorem positiveBand_mode_valid (H : Harmonics) (j : ModeIndex) {f : Wave}
    (hBand : positiveBand f) : Amplitude (mode H j f) := by
  refine ⟨fun a => (mode_compact H j a hBand).1.memLp_of_hasCompactSupport
    (mode_compact H j a hBand).2, Eventually.of_forall fun k => ?_⟩
  by_cases hj : j.type = .scalar
  · simp [Screen, mode, tt, angularFiber, hj]
  by_cases hk : k = 0
  · subst k
    simp [Screen, mode]
  let n := ‖k‖⁻¹ • k
  have hn : ‖n‖ = 1 := norm_smul_inv_norm hk
  obtain ⟨hs, ht, hm⟩ := tensorHarmonic_screen H j hn
  let U := tensorHarmonic H j n
  have hsym (i l : Axis) : U i l = U l i :=
    (congrArg (fun M : Mat3 => M i l) hs).symm
  have htrace : ∑ i, U i i = 0 := ht
  have hmul (l : Axis) : ∑ i, k i * U i l = 0 := by
    have hu : ∑ i, U l i * n i = 0 := congrFun hm l
    have hk' : k = ‖k‖ • n := by
      dsimp [n]
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hk)]
    calc
      _ = ‖k‖ * (∑ i, U l i * n i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hsym i l, congrArg (fun a : Space3 => a i) hk']
        change ‖k‖ * n i * U l i = _
        ring
      _ = 0 := by rw [hu, mul_zero]
  simp only [Screen, mode, tt, angularFiber, hj, ite_false, Sum.elim_inl]
  change (∀ i l, f ‖k‖ * (U i l : ℂ) / ‖k‖ = f ‖k‖ * (U l i : ℂ) / ‖k‖) ∧ _ ∧ _
  refine ⟨fun i l => by rw [hsym], ?_, fun l => ?_⟩
  · rw [← Finset.sum_div, ← Finset.mul_sum, ← Complex.ofReal_sum, htrace]
    simp
  · simp_rw [← mul_div_assoc, mul_left_comm (_ : ℂ) (f ‖k‖)]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    push_cast [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [hmul]
    simp

/-- The physical phases in the full ear list preserve the wave support.
The prescribed dilation then gives a valid Fock amplitude on every row. -/
theorem sounded_valid {c : Constants} {n : ℕ} (d : Ear n) (H : Harmonics) {R : ℝ}
    (hR : 0 < R) (hBand : ∀ j, positiveBand (d.form j)) (j : Fin n) :
    Amplitude (sounded d c H R j) := by
  apply QG.Boson.dilate_valid (show 0 < length c R from mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)))
  apply positiveBand_mode_valid
  have hSupport : tsupport (fun a => cis (-d.dist j * a / R) * d.form j a) ⊆
      tsupport (d.form j) := tsupport_mul_subset_right
  refine ⟨fun l => ?_, (hBand j).2.1.of_isClosed_subset isClosed_closure hSupport,
    hSupport.trans (hBand j).2.2⟩
  have hPhase : ContDiff ℝ l (fun a : ℝ => cis (-d.dist j * a / R)) := by
    have hr : ContDiff ℝ l (fun a : ℝ => -d.dist j * a / R) := by fun_prop
    have hc := Complex.ofRealCLM.contDiff.comp hr
    exact (contDiff_const.mul hc).cexp
  exact hPhase.mul ((hBand j).1 l)

end QG.Scalar.Evaporation
