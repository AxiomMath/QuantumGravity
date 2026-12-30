import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedFluxTame

/-! First physical derivatives of the same undivided Taylor coefficients
that occur in the projected carrier evolution. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderMassTail_eval from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout

/-- The nonconstant physical coefficient, with `none` indexing the
velocity mass perturbation. -/
def reducedUndividedCoefficientTailValue (c : Constants) (k : Option ReducedCoefficient)
    (z : ReducedComponent → ℝ) : ℝ :=
  k.elim (reducedMassPerturbation z) fun i =>
    -reducedInverse z 0 0 * reducedCoefficient c i z - reducedCoefficient c i 0

/-- The coefficient densities used in the undivided principal and
quadratic terms, and the velocity mass perturbation. -/
def cylinderUndividedCoefficient {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s : ℕ) (A : ReducedComponent → HarmonicLp 1) (k : Option ReducedCoefficient) : CylinderL1 :=
  k.elim (cylinderMassSource M s A) fun i =>
    normalizedCylinderCoefficient s (undividedCoefficientTail P M s A i)

private theorem analyticAt_reducedUndividedCoefficientTailValue (c : Constants)
    (k : Option ReducedCoefficient) :
    AnalyticAt ℝ (reducedUndividedCoefficientTailValue c k) 0 := by
  cases k with
  | none => exact analyticAt_reducedMassPerturbation
  | some i =>
    exact ((analyticAt_reducedInverse 0 0).fun_neg.fun_mul
      (analyticAt_reducedCoefficient c i)).fun_sub analyticAt_const

private theorem reducedUndividedCoefficientTailValue_zero (c : Constants)
    (k : Option ReducedCoefficient) : reducedUndividedCoefficientTailValue c k 0 = 0 := by
  cases k with
  | none => exact reducedMassPerturbation_zero
  | some i => simp [reducedUndividedCoefficientTailValue, reducedInverse_zero]

/-- At every lifted readout in the fitted chart, the cylindrical
coefficient is the analytic tail times the Fourier normalization. -/
theorem evalMode_cylinderUndividedCoefficient {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (Q θ : ℝ) (x : Space3)
    {A : ReducedComponent → HarmonicLp 1} (hP : P.Fits s A) (hM : M.Fits s A)
    (z : ReducedComponent → ℝ) (hread : ∀ j, evalMode Q (sourceDensity s (A j)) θ x = (z j : ℂ))
    (hRad : ∀ i, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hRadM : z ∈ eball (0 : ReducedComponent → ℝ) M.radius) (k : Option ReducedCoefficient) :
    evalMode Q (fun l ξ => cylinderUndividedCoefficient P M s A k (l,ξ)) θ x =
      ((auxFourierNormalization * reducedUndividedCoefficientTailValue c k z : ℝ) : ℂ) := by
  have hCoeff (b : HarmonicLp 1) :
      evalMode Q (fun l ξ => normalizedCylinderCoefficient s b (l,ξ)) θ x =
        (auxFourierNormalization : ℂ) * evalMode Q (sourceDensity s b) θ x :=
    (evalMode_congr_ae Q θ x (cylinder_ae_section (normalizedCylinderCoefficient_ae s b))).trans
      (evalMode_const_mul Q θ x _ _)
  rw [Complex.ofReal_mul]
  cases k with
  | none =>
    change evalMode Q (fun l ξ => cylinderMassSource M s A (l,ξ)) θ x =
      (auxFourierNormalization : ℂ) * (reducedMassPerturbation z : ℂ)
    unfold cylinderMassSource
    rw [hCoeff]
    exact congrArg ((auxFourierNormalization : ℂ) * ·)
      (cylinderMassTail_eval M s Q θ x hM z hread hRadM)
  | some i =>
    change evalMode Q (fun l ξ => normalizedCylinderCoefficient s (undividedCoefficientTail P M s A i) (l,ξ)) θ x = _
    rw [hCoeff]
    apply congrArg ((auxFourierNormalization : ℂ) * ·)
    have h := evalMode_undividedCoefficientTail P M s Q θ x hP hM z hread i (hRad i) hRadM
    change _ = ((-reducedInverse z 0 0 * reducedCoefficient c i z - reducedCoefficient c i 0 : ℝ) : ℂ)
    rw [Complex.ofReal_sub, ← h]
    ring

private theorem exists_nearZero_differential_bound (f : (ReducedComponent → ℝ) → ℝ)
    (hf : AnalyticAt ℝ f 0) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ z, ‖z‖ < δ → HasFDerivAt f (fderiv ℝ f z) z ∧ ‖fderiv ℝ f z‖ ≤ K ∧
        ‖f z - f 0‖ ≤ K * ‖z‖ := by
  have hC := hf.contDiffAt (n := (1 : ℕ∞ω))
  have hD := (hC.continuousAt_fderiv one_ne_zero).norm
  let K := ‖fderiv ℝ f 0‖ + 1
  have hK : 0 ≤ K := by positivity
  have hnear := hD.eventually (gt_mem_nhds (show ‖fderiv ℝ f 0‖ < K by simp [K]))
  have hdiff := (hC.eventually (by decide)).mono fun z hz => hz.differentiableAt one_ne_zero
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hdiff.and hnear)
  refine ⟨δ, K, hδ, hK, ?_⟩
  have hBound (z : ReducedComponent → ℝ) (hz : z ∈ ball 0 δ) := hb hz
  intro z hz
  have hz' : z ∈ ball (0 : ReducedComponent → ℝ) δ := by simpa [mem_ball, dist_zero_right] using hz
  have hvariation := (convex_ball (0 : ReducedComponent → ℝ) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hBound y hy).1) (fun y hy => (hBound y hy).2.le)
    (mem_ball_self hδ) hz'
  exact ⟨(hBound z hz').1.hasFDerivAt, (hBound z hz').2.le, by simpa using hvariation⟩

/-- The exact coefficient readout inherits a first derivative bound
along any differentiable reached configuration readout. The parameter
may be time, an ordinary or rescaled spatial line, the phase, or a
lifted characteristic. No carrier or cutoff enters the constant. -/
theorem exists_hasDerivAt_cylinderUndividedCoefficient_readout_bound (c : Constants)
    (k : Option ReducedCoefficient) : ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
    ∀ (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (Q : ℝ)
      (A : ℝ → ReducedComponent → HarmonicLp 1) (θ : ℝ → ℝ) (x : ℝ → Space3)
      (z : ℝ → ReducedComponent → ℝ) (t : ℝ) (v : ReducedComponent → ℝ),
      ‖z t‖ < δ → HasDerivAt z v t →
      (∀ᶠ y in 𝓝 t, P.Fits s (A y) ∧ M.Fits s (A y) ∧
        (∀ i, z y ∈ eball (0 : ReducedComponent → ℝ) (P.radius i)) ∧
        z y ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧
        ∀ j, evalMode Q (sourceDensity s (A y j)) (θ y) (x y) = (z y j : ℂ)) →
      let f y := (evalMode Q (fun l ξ => cylinderUndividedCoefficient P M s (A y) k (l,ξ)) (θ y) (x y)).re
      ‖f t‖ ≤ K * ‖z t‖ ∧ ∃ df : ℝ, HasDerivAt f df t ∧ ‖df‖ ≤ K * ‖v‖ := by
  let g := reducedUndividedCoefficientTailValue c k
  obtain ⟨δ,K,hδ,hK,hBound⟩ :=
    exists_nearZero_differential_bound g (analyticAt_reducedUndividedCoefficientTailValue c k)
  refine ⟨δ, ‖auxFourierNormalization‖ * K, hδ, mul_nonneg (norm_nonneg _) hK, ?_⟩
  intro P M s Q A θ x z t v hSmall hz hRead f
  have hEq : f =ᶠ[𝓝 t] fun y => auxFourierNormalization * g (z y) :=
    hRead.mono fun y ⟨hP,hM,hRad,hRadM,hVal⟩ => congrArg Complex.re
      (evalMode_cylinderUndividedCoefficient P M s Q (θ y) (x y) hP hM (z y) hVal hRad hRadM k)
  obtain ⟨hD,hDn,hValue⟩ := hBound (z t) hSmall
  rw [show g 0 = 0 from reducedUndividedCoefficientTailValue_zero _ _ , sub_zero] at hValue
  refine ⟨?_, auxFourierNormalization * fderiv ℝ g (z t) v, ?_, ?_⟩
  · rw [hEq.eq_of_nhds, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hValue (norm_nonneg _)
  · exact ((hD.comp_hasDerivAt t hz).const_mul auxFourierNormalization).congr_of_eventuallyEq hEq
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ g (z t)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hDn (norm_nonneg _))) (norm_nonneg _)

end QG.Scalar.Geometry.AuxiliaryPrice
