import QG.Scalar.BlackHoles.Records.Release.ReleasedPhaseChart

/-! Integrate pointwise removal-defect budgets through the original
adjoint released Fourier kernels. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape QG.ScalarModel.Null
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn

namespace QG.Scalar.Records

open private arrayNorm_sq from QG.Scalar.BlackHoles.Records.Memory.JoinPromptArrayBudget
open private ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev ResidualModes := ↥(joinOnlyPart Q)
private abbrev residualMeasure (I : QG.Canonical.BH.Inputs B) (R : ℝ) : Measure ReleaseIndex :=
  (I.released.placement R).labelMeasure.prod volume

set_option maxHeartbeats 2200000 in
/-- A pointwise squared bound for the projected rows can be integrated on the
original release measure. The residual must give the exact difference of the
measured coefficients against each original capped Fourier kernel. -/
theorem releasedCappedRemoval_le_of_residual_rows {ι : Type} [Fintype ι] {K : Hilbert}
    (V : Run Q r)
    (U : Unitary (Register (ResidualModes (Q := Q))) (Register (ResidualModes (Q := Q))))
    (S₀ : Op (Register (ResidualModes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    {g : ReleaseIndex → x.H.E} (hg : MemLp g 2 (residualMeasure I R))
    (target : JoinOldRemovalIndex V → (Register (ResidualModes (Q := Q))).E)
    (rows : ReleaseIndex → ι → K.E)
    (read : ReleaseIndex → (WithLp 2 (ι → K.E) →L[ℂ] x.H.E))
    (cost : ReleaseIndex → ℝ) {L budget : ℝ} :
    let residual := fun z => read z (WithLp.toLp 2 (rows z))
    (∀ᵐ z ∂residualMeasure I R, ‖read z‖ ≤ L) →
    (∀ᵐ z ∂residualMeasure I R, (∑ a, ‖rows z a‖ ^ 2) ≤ cost z) →
    AEStronglyMeasurable residual (residualMeasure I R) →
    (∀ a j, (U.symm (target a)).ofLp j =
      (Real.sqrt ((a.2.2.2.val j : ℝ) + 1) : ℂ) *
        ((∫ z, ⟪releasedCappedKernel V U I a j z, g z⟫_ℂ ∂residualMeasure I R) -
          ∫ z, ⟪releasedCappedKernel V U I a j z, residual z⟫_ℂ ∂residualMeasure I R)) →
    (∫⁻ z, ENNReal.ofReal (L ^ 2 * cost z) ∂residualMeasure I R) ≤ ENNReal.ofReal budget →
    0 ≤ budget →
    (∑ a, ‖S₀ (releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp g)) a -
      target a)‖ ^ 2) ≤
      (‖S₀‖ ^ 2 * V.oldReceipt.cap) * budget := by
  intro residual hReadBound hRows hMeas hPair hIntegral hBudget
  have hPoint : ∀ᵐ z ∂residualMeasure I R, ‖residual z‖ ^ 2 ≤ L ^ 2 * cost z := by
    filter_upwards [hReadBound, hRows] with z hRead hRow
    calc
      ‖read z (WithLp.toLp 2 (rows z))‖ ^ 2 ≤ (L * ‖WithLp.toLp 2 (rows z)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((read z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hRead (norm_nonneg _))) 2
      _ = L ^ 2 * (∑ a, ‖rows z a‖ ^ 2) := by rw [mul_pow, arrayNorm_sq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hRow (sq_nonneg _)
  have hBudget' : (∫⁻ z, ENNReal.ofReal (‖residual z‖ ^ 2) ∂residualMeasure I R) ≤
      ENNReal.ofReal budget :=
    (lintegral_mono_ae (hPoint.mono fun _ hz => ENNReal.ofReal_le_ofReal hz)).trans hIntegral
  have hResidual : MemLp residual 2 (residualMeasure I R) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hMeas]
    have he (z : ReleaseIndex) : ‖residual z‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖residual z‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      norm_cast
    simp_rw [ENNReal.toReal_ofNat, he]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hBudget'.trans_lt ENNReal.ofReal_lt_top).ne
  let out := I.released.fourier R true (hResidual.toLp residual)
  have hEq (a : JoinOldRemovalIndex V) :
      releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp g)) a - target a =
        releasedCappedRemoval V U I out a := by
    apply U.symm.injective
    rw [map_sub]
    apply PiLp.ext
    intro j
    change
      (U.symm (releasedCappedRemoval V U I (I.released.fourier R true (hg.toLp g)) a)).ofLp j -
        (U.symm (target a)).ofLp j =
        (U.symm (releasedCappedRemoval V U I
          (I.released.fourier R true (hResidual.toLp residual)) a)).ofLp j
    rw [releasedCappedRemoval_section_entry V U I hg a j,
      releasedCappedRemoval_section_entry V U I hResidual a j, hPair a j, mul_sub, sub_sub_cancel]
  have hZero (a : JoinOldRemovalIndex V) : releasedCappedRemoval V U I 0 a = 0 := by
    simp [releasedCappedRemoval, receiptCappedRemovalFromTests]
    rfl
  have hNorm : ‖hResidual.toLp residual‖ ^ 2 ≤ budget := by
    apply (ENNReal.ofReal_le_ofReal_iff hBudget).mp
    rw [ofReal_norm_sq_L2]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hBudget'
    filter_upwards [hResidual.coeFn_toLp] with z hz
    rw [hz]
  have hBound := releasedCappedRemoval_difference_le V U S₀ I out 0
  simp_rw [hZero, sub_zero] at hBound
  simp only [hEq]
  exact hBound.trans (mul_le_mul_of_nonneg_left
    (show ‖out‖ ^ 2 ≤ budget by rw [show ‖out‖ = ‖hResidual.toLp residual‖ from
      (I.released.fourier R true).norm_map _]; exact hNorm) (by positivity))

end QG.Scalar.Records
