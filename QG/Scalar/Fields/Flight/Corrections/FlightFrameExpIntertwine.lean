import QG.Scalar.Fields.Flight.Corrections.FlightFrameDuhamel

noncomputable section

namespace QG.Scalar.Fields
open Set
set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem flight_frame_exp_intertwine (A : F →L[ℝ] F) (B : E →L[ℂ] E) (S : E →L[ℝ] F)
    (h : ∀ u, A (S u) = S (B u)) (u : E) :
    NormedSpace.exp A (S u) = S (NormedSpace.exp B u) := by
  let v (s : ℝ) : F := S (NormedSpace.exp ((s : ℂ) • B) u)
  have hv (s : ℝ) : HasDerivAt v (A (v s)) s := by
    have hTime : HasDerivAt Complex.ofRealCLM (Complex.ofRealCLM 1) s :=
      Complex.ofRealCLM.hasDerivAt
    have hPath : HasDerivAt (fun q : ℝ => NormedSpace.exp ((q : ℂ) • B))
        (B * NormedSpace.exp ((s : ℂ) • B)) s := by
      have hComplex := hasDerivAt_exp_smul_const' (𝕂 := ℂ) B (s : ℂ)
      have hReal := (hComplex.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hTime
      change HasDerivAt (fun q : ℝ => NormedSpace.exp ((q : ℂ) • B))
        (Complex.ofRealCLM 1 • (B * NormedSpace.exp ((s : ℂ) • B))) s at hReal
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using hReal
    have hPoint := ((ContinuousLinearMap.apply ℂ E u).restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt s hPath
    change HasDerivAt v (A (S (NormedSpace.exp ((s : ℂ) • B) u))) s
    rw [h]
    exact S.hasFDerivAt.comp_hasDerivAt s hPoint
  have hZero : v 0 = S u := by
    simp only [v, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  have hOne : v 1 = S (NormedSpace.exp B u) := by
    simp only [v, Complex.ofReal_one, one_smul]
  have hResidual (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) : ‖A (v s) - A (v s)‖ ≤ 0 := by
    rw [sub_self, norm_zero]
  have hEstimate := flight_frame_duhamel A (S u) (fun s _ => hv s) le_rfl hResidual
  rw [hZero, hOne, sub_self, norm_zero, add_zero, mul_zero] at hEstimate
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hEstimate (norm_nonneg _)))

theorem flight_frame_exp_real (B : E →L[ℂ] E) (u : E) :
    NormedSpace.exp (B.restrictScalars ℝ) u = NormedSpace.exp B u := by
  exact flight_frame_exp_intertwine (B.restrictScalars ℝ) B
    (ContinuousLinearMap.id ℝ E) (fun _ => rfl) u

end QG.Scalar.Fields
