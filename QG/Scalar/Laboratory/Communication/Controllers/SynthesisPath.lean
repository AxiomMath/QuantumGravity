import QG.Scalar.Laboratory.Communication.Controllers.DialFlow

/-! The differentiated synthesis is the frame adjoint of the actual low orbit. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

open private Sections dialOp dialOp_le readFrame readFrame_apply readFrame_le
  from QG.Scalar.Laboratory.Communication.Controllers.Interaction

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

/-- The actual signed low orbit has a continuously differentiable
synthesis. The compressed equation has a residual controlled by the loss
of squared norm under the original frame adjoint. -/
theorem synthesisPath_of_lowWait (U : Canonical.Timing.StockBand A j ε)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hj : 2 ≤ j)
    (hK : U.kernel = interaction U.labels hj U.d)
    (v : Forty → x.H.E) (hv : MemLp v 2 volume) (h : ℝ) :
    ∃ b r : ℝ → x.H.E, Continuous b ∧ Continuous r ∧
      (∀ s, highColumn U.labels (fun X => Canonical.Timing.lowWait U X (h * s) (v X)) (b s)) ∧
      (∀ s, HasDerivAt b ((-Complex.I * (h / physicalS j : ℝ)) • U.kernel (b s) + r s) s) ∧
      ∀ s, ‖r s‖ ^ 2 ≤ (|h / physicalS j| * ‖U.d‖)^2 * (‖hv.toLp v‖^2 - ‖b s‖^2) := by
  let F := readFrame U.labels hj
  let T := dialOp x j U.d
  let q : ℂ := -Complex.I * (h / physicalS j : ℝ)
  let u (s : ℝ) := dialFlow x j U.d (h * s) (hv.toLp v)
  let b (s : ℝ) := F.adjoint (u s)
  let e (s : ℝ) := u s - F (b s)
  let r (s : ℝ) := q • F.adjoint (T (e s))
  have hD (s : ℝ) : HasDerivAt u (q • T (u s)) s :=
    dialFlow_hasDerivAt (j := j) U.d h (hv.toLp v) s
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun s => (hD s).continuousAt
  have hb : Continuous b := F.adjoint.continuous.comp hu
  have he : Continuous e := hu.sub (F.continuous.comp hb)
  have hr : Continuous r :=
    continuous_const.smul ((F.adjoint.continuous.comp T.continuous).comp he)
  have hF : ‖F‖ ≤ 1 := readFrame_le U.labels hj
  have hAdj : ‖F.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hT : ‖T‖ ≤ ‖U.d‖ := dialOp_le
  have hContract (z : x.H.E) : ‖F z‖ ≤ ‖z‖ :=
    (F.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
  have hContractAdj (z : Sections x) : ‖F.adjoint z‖ ≤ ‖z‖ :=
    (F.adjoint.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hAdj)
  refine ⟨b, r, hb, hr, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · have hAE : ⇑(u s) =ᵐ[volume] fun X => Canonical.Timing.lowWait U X (h * s) (v X) :=
      (dialFlow_eq_lowWait U hB (h * s) (hv.toLp v)).trans
        (hv.coeFn_toLp.mono fun X hX => congrArg (Canonical.Timing.lowWait U X (h * s)) hX)
    refine ⟨MemLp.ae_eq hAE (Lp.memLp (u s)), fun z => ?_⟩
    change ⟪z, F.adjoint (u s)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [readFrame_apply U.labels hj z, hAE] with X hF hU
    change ⟪readFrame U.labels hj z X, u s X⟫_ℂ = _
    rw [hF, hU]
  · have hb' := (F.adjoint.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hD s)
    change HasDerivAt b (F.adjoint (q • T (u s))) s at hb'
    have hComp (z : x.H.E) : U.kernel z = F.adjoint (T (F z)) := by
      rw [hK]
      rfl
    change HasDerivAt b (q • U.kernel (b s) + r s) s
    convert hb' using 1
    rw [hComp]
    simp only [r, e, map_sub, map_smul, smul_sub]
    abel
  · have hNormU : ‖u s‖ = ‖hv.toLp v‖ := dialFlow_norm U.d U.symmetry.1 _ _
    have hDefect : ‖e s‖^2 ≤ ‖hv.toLp v‖^2 - ‖b s‖^2 := by
      have hPair : RCLike.re ⟪u s, F (b s)⟫_ℂ = ‖b s‖^2 := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact (norm_sq_eq_re_inner (𝕜 := ℂ) (b s)).symm
      have hSq := pow_le_pow_left₀ (norm_nonneg _) (hContract (b s)) 2
      change ‖u s - F (b s)‖^2 ≤ _
      rw [norm_sub_sq (𝕜 := ℂ), hPair, hNormU]
      linarith only [hSq]
    have hq : ‖q‖ = |h / physicalS j| := by
      simp [q, Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hRes : ‖r s‖ ≤ (|h / physicalS j| * ‖U.d‖) * ‖e s‖ := by
      change ‖q • F.adjoint (T (e s))‖ ≤ _
      rw [norm_smul, hq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (hContractAdj _).trans ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)))
    exact ((pow_le_pow_left₀ (norm_nonneg _) hRes 2).trans_eq (mul_pow _ _ _)).trans
      (mul_le_mul_of_nonneg_left hDefect (sq_nonneg _))

end QG.Scalar.Measurements.Laboratory
