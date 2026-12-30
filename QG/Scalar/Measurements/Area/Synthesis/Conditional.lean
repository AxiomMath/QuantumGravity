import QG.Scalar.Measurements.Area.Synthesis.Multipliers
import QG.Scalar.Measurements.Area.Synthesis.PhysicalWhiteColumn

/-! A bounded left multiplier on a truncating support and the exact
conditional generating column of the physical Weyl. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Measurements.Area.Physical
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The left multiplier of III `ent-left-mult`, cut to the chosen support.
The fixed inputs are `Uu`, `Vu`, the corrected one-slot contraction
`UA B_L(u,u)` and the corrected centered Wick tensor. -/
def conditionalLeftMultiplier (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (uU uV corrected : realFrameSpace) (Qtilde : WickForm) (E : Set (ℕ → ℝ)) :
    (ℕ → ℝ) → ℂ :=
  E.indicator fun y => Complex.exp
    (((-whiteLinear b uU y / 2 + ‖uV‖^2 / 4 : ℝ) : ℂ) +
      Complex.I * (((-Qtilde.quadraticPart.random b y -
        whiteLinear b corrected y / (2 * c.hbar) +
        scaledShear A hL uV uV uV / (6 * c.hbar)) / L : ℝ) : ℂ))

/-- The exponent of III `ent-cond-gen` on the original Gaussian space. -/
def conditionalExponent (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (uU uV corrected : realFrameSpace) (Qtilde : WickForm) (y : ℕ → ℝ) : ℂ :=
  (whiteLinear b (uV - uU) y : ℂ) / 2 +
    Complex.I * (((physicalCenteredWick A hL b uV y -
      Qtilde.quadraticPart.random b y +
      whiteLinear b (scaledShearVector A hL uV uV - corrected) y / (2 * c.hbar)) / L : ℝ) : ℂ)

theorem conditionalLeftMultiplier_norm_le (A : Shear c) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (uU uV corrected : realFrameSpace) (Qtilde : WickForm)
    (E : Set (ℕ → ℝ)) {M : ℝ}
    (hCut : ∀ᵐ y ∂Gaussian.law, y ∈ E → -whiteLinear b uU y / 2 + ‖uV‖^2 / 4 ≤ M) :
    ∀ᵐ y ∂Gaussian.law,
      ‖conditionalLeftMultiplier A hL b uU uV corrected Qtilde E y‖ ≤ Real.exp M := by
  classical
  filter_upwards [hCut] with y hy
  by_cases hE : y ∈ E
  · simpa only [conditionalLeftMultiplier, indicator_of_mem hE, Complex.norm_exp,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] using Real.exp_le_exp.mpr (hy hE)
  · simp only [conditionalLeftMultiplier, indicator_of_notMem hE, norm_zero]
    exact (Real.exp_pos M).le

/-- On a fixed deterministic exterior shift, the product of the truncated
left multiplier and the actual pulled physical Weyl belongs to the exact
interval commutant and has the specified Gaussian vacuum column. The
factorization `hRep` supplies measurability of the cut symbol in the chosen
exterior variables. -/
theorem conditionalColumn_mem_interval_commutant {ι : Type}
    (w : Field x) (B : FlatInverse e H I) (species : Set Species) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary S b)
    {L : ℝ} (hL : 0 < L) (u : ι → realFrameSpace)
    (hu : ∀ i Y, chosen species Y → smoothList Y I.range → ⟪u i, shift (B.test Y)⟫_ℝ = 0)
    (uU uV corrected : realFrameSpace) (Qtilde : WickForm)
    (E : Set (ℕ → ℝ)) {M : ℝ}
    (hCut : ∀ᵐ y ∂Gaussian.law, y ∈ E → -whiteLinear b uU y / 2 + ‖uV‖^2 / 4 ≤ M)
    (hW : unitaryOp (pulledWeyl w L (whiteShiftAmplitude uV)) ∈
      commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L))
    (ψ : (ι → ℝ) → ℂ) (hψ : Measurable ψ)
    (hRep : ∀ᵐ y ∂Gaussian.law, ψ (whiteVariables b u y) =
      conditionalLeftMultiplier A hL b uU uV corrected Qtilde E y) :
    ∃ T : Op x.H,
      T ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) ∧
      ‖T‖ ≤ Real.exp M ∧
      (∀ v : x.H.E, ∀ᵐ y ∂Gaussian.law,
        S.gaussian b (T v) y =
          conditionalLeftMultiplier A hL b uU uV corrected Qtilde E y *
            S.gaussian b (pulledWeyl w L (whiteShiftAmplitude uV) v) y) ∧
      ∀ᵐ y ∂Gaussian.law, S.gaussian b (T S.vac) y =
        E.indicator (fun z => Complex.exp (conditionalExponent A hL b uU uV corrected Qtilde z)) y := by
  let W := pulledWeyl w L (whiteShiftAmplitude uV)
  have hC : ∀ᵐ y ∂Gaussian.law, ‖ψ (whiteVariables b u y)‖ ≤ Real.exp M := by
    filter_upwards [hRep, conditionalLeftMultiplier_norm_le A hL b uU uV corrected Qtilde E hCut]
      with y hEq hNorm
    rw [hEq]
    exact hNorm
  let G := gaussianMultiplier S b (ψ ∘ whiteVariables b u)
    (hψ.comp (whiteVariables_measurable b u)).aestronglyMeasurable hC
  let T : Op x.H := G * unitaryOp W
  have hAct (v : x.H.E) : ∀ᵐ y ∂Gaussian.law, S.gaussian b (T v) y =
      conditionalLeftMultiplier A hL b uU uV corrected Qtilde E y * S.gaussian b (W v) y := by
    filter_upwards [gaussianMultiplier_apply_ae S b (ψ ∘ whiteVariables b u)
      (hψ.comp (whiteVariables_measurable b u)).aestronglyMeasurable hC (W v), hRep]
      with y hMul hEq
    change S.gaussian b (G (W v)) y = _
    rw [hMul, Function.comp_apply, hEq]
  refine ⟨T, ?_, ?_, hAct, ?_⟩
  · intro D hD
    exact (gaussianMultiplier_mem_interval_commutant w B species A S b hBoundary hL u hu ψ hψ hC
      D hD).mul_left (hW D hD)
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos M).le
    intro v
    change ‖G (W v)‖ ≤ _
    exact (G.le_opNorm (W v)).trans (by
      rw [W.norm_map]
      exact mul_le_mul_of_nonneg_right
        (gaussianMultiplier_norm_le S b _ _ (Real.exp_pos M).le hC) (norm_nonneg _))
  · classical
    filter_upwards [hAct S.vac, gaussian_pulledWeyl_whiteShift w A S b hBoundary hL uV,
      whiteLinear_sub_ae b uV uU,
      whiteLinear_sub_ae b (scaledShearVector A hL uV uV) corrected]
      with y hy hWhite hLinear hCorrected
    rw [hy]
    change S.gaussian b (W S.vac) y = _ at hWhite
    rw [hWhite]
    by_cases hE : y ∈ E
    · rw [conditionalLeftMultiplier, indicator_of_mem hE, indicator_of_mem hE, ← Complex.exp_add]
      congr 1
      simp only [conditionalExponent, hLinear, hCorrected]
      push_cast
      ring
    · simp only [conditionalLeftMultiplier, indicator_of_notMem hE, zero_mul]

end QG.Scalar.Measurements.Area.Synthesis
