import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnProjection

/-! The actual transfer estimate supplies all three recovery defects once
its input is the sampled vacuum projection in the common return chart. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.IncidentCalibration QG.Canonical.ReleasedColumn
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

private theorem incidentCoefficients_norm {α : Type} [MeasurableSpace α] {μ : Measure α}
    (A : Coefficients (x := x) x.H α μ) (v : x.H.E) : ‖(A.square v).toLp (A.read v)‖ = ‖v‖ := by
  let out := (A.square v).toLp (A.read v)
  have hInner : ⟪out, out⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [L2.inner_def, ← A.inner]
    apply integral_congr_ae
    filter_upwards [(A.square v).coeFn_toLp] with p hp
    change out p = A.read v p at hp
    rw [hp]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hInner
  have hSq : ‖out‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hInner
  exact le_antisymm (le_of_sq_le_sq hSq.le (norm_nonneg _))
    (le_of_sq_le_sq hSq.ge (norm_nonneg _))

/-- At transfer order `4*n`, the forward and nonlive defects on the unit
ball are at most `5*R⁻ⁿ` and `3*R⁻ⁿ`, respectively. The working cut costs
at most `R⁻²ⁿ`. All three compare the original returned and stopped vectors. -/
theorem incidentReturn_defects_of_transfer {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (hOne : 1 ≤ R) (v : x.H.E) (hv : ‖v‖ ≤ 1)
    (n : ℕ) (hAgree : incidentReturnAgreement C v)
    (hTransfer : a.released.transfers R hR t v (4*n)) :
    incidentReapplicationError C hR v ≤ 5 * (R^n)⁻¹ ∧
      ‖T.decode R t v - T.live (T.decode R t v)‖ ≤ 3 * (R^n)⁻¹ ∧
      ‖f.stopped.symm v - (a.released.placement R).working (f.stopped.symm v)‖ ≤ (R^(2*n))⁻¹ := by
  obtain ⟨hInput, hPyth, hqLive⟩ := incidentReturn_projection C v hAgree
  let d := T.decode R t v
  let y := C.pre d
  let q := hInput.toLp (incidentTransferInput a R t v)
  let P := a.released.placement R
  let stopped := f.stopped.symm v
  let out := (P.output.square (P.working stopped)).toLp (P.output.read (P.working stopped))
  let U := a.released.whole R hR t true
  let e := (R^n)⁻¹
  have he : 0 ≤ e := by dsimp [e]; positivity
  have heOne : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOne)
  have hPow : (R^(2*n))⁻¹ = e^2 := by rw [Nat.mul_comm 2 n, pow_mul, ← inv_pow]
  have hPow4 : (R^(4*n))⁻¹ = e^4 := by rw [Nat.mul_comm 4 n, pow_mul, ← inv_pow]
  have hTransfer2 : a.released.transfers R hR t v (2*(2*n)) := by simpa [← Nat.mul_assoc] using hTransfer
  have hWork := working_error_le_of_transfers a R hR t v (2*n) hTransfer2
  have hSqrt : Real.sqrt (2 * (R^(4*n))⁻¹) ≤ 2 * e^2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hPow4]
    nlinarith only [pow_nonneg he 4]
  have hOut : ‖out - U q‖ ≤ 2 * e^2 :=
    ((Real.le_sqrt (norm_nonneg _) (by positivity)).2
      (incidentTransfer_output_error_sq hR v (4*n) hInput hTransfer)).trans hSqrt
  have hLength : ‖v‖ ≤ ‖q‖ + 3 * e^2 := by
    have hs : ‖stopped‖ = ‖v‖ := f.stopped.symm.norm_map v
    have ho : ‖out‖ = ‖P.working stopped‖ := incidentCoefficients_norm P.output _
    have hU : ‖U q‖ = ‖q‖ := U.norm_map q
    have hsTri := norm_sub_le_norm_sub_add_norm_sub stopped (P.working stopped) 0
    have hoTri := norm_sub_le_norm_sub_add_norm_sub out (U q) 0
    simp only [sub_zero, hs, ← ho] at hsTri
    simp only [sub_zero, hU] at hoTri
    rw [hPow] at hWork
    linarith only [hsTri, hoTri, hWork, hOut]
  have hMass : (B.Y.μ t v).real incidentLiveSet = ‖T.live d‖ ^ 2 := by
    rw [T.weights R t v]
    exact T.labels.mass (T.original d) incidentLiveSet measurableSet_incidentLiveSet
  have hNonlive : ‖d - T.live d‖ ^ 2 = ‖v‖ ^ 2 - ‖T.live d‖ ^ 2 :=
    (incident_nonlive_error_sq T R t v).trans (by rw [hMass])
  have hLive : ‖T.live d‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [hNonlive, sq_nonneg ‖d - T.live d‖]
  have hqNorm : ‖q‖ ≤ ‖v‖ := hqLive.trans hLive
  have hGap : ‖v‖ ^ 2 - ‖q‖ ^ 2 ≤ 6 * e^2 := calc
    _ = (‖v‖ - ‖q‖) * (‖v‖ + ‖q‖) := by ring
    _ ≤ (3 * e^2) * 2 := mul_le_mul (by linarith only [hLength])
      (by linarith only [hv, hqNorm]) (by positivity) (by positivity)
    _ = _ := by ring
  have hyNorm : ‖y‖ ≤ ‖v‖ := by
    have hO : IsStarProjection T.original := ⟨T.originalProjection.2, T.originalProjection.1⟩
    rw [C.full, ← (T.decode R t).norm_map v]
    have h := mul_le_mul_of_nonneg_right hO.norm_le (norm_nonneg d)
    exact (T.original.le_opNorm d).trans (by simpa only [one_mul] using h)
  have hSection : ‖y - q‖ ≤ 3 * e := by
    apply le_of_sq_le_sq _ (by positivity)
    have hYSq := pow_le_pow_left₀ (norm_nonneg _) hyNorm 2
    nlinarith only [hPyth, hGap, hYSq, sq_nonneg e]
  have hLiveSq := pow_le_pow_left₀ (norm_nonneg _) hqLive 2
  have hNonliveNorm : ‖d - T.live d‖ ≤ 3 * e := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hNonlive, hGap, hLiveSq, sq_nonneg e]
  refine ⟨?_, hNonliveNorm, hWork⟩
  have hFor := incidentReapplicationError_le_of_transfer C hR v (4*n) hInput hTransfer
  have heSq : e^2 ≤ e := by nlinarith only [mul_nonneg he (sub_nonneg.mpr heOne)]
  linarith only [hFor, hSection, hSqrt, heSq]

/-- The literal transfer on the original stopped vector gives recovery
on the same return chart, from transfer order `4*(m+2)` and `R ≥ 5`. -/
theorem returnChart_recovers_of_incidentReturnAgreement {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (hLarge : 5 ≤ R) (v : x.H.E) (hv : ‖v‖ ≤ 1)
    (m : ℕ) (hAgree : incidentReturnAgreement C v)
    (hTransfer : a.released.transfers R hR t v (4*(m+2))) : C.recovers hR v m := by
  have hOne : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 5).trans hLarge
  obtain ⟨hF, hN, hW⟩ := incidentReturn_defects_of_transfer C hR hOne v hv (m+2) hAgree hTransfer
  have hScale : 5 * (R^(m+2))⁻¹ ≤ (R^(m+1))⁻¹ := calc
    _ = (5/R) * (R^(m+1))⁻¹ := by simp [pow_succ, div_eq_mul_inv, mul_inv_rev, mul_assoc]
    _ ≤ 1 * (R^(m+1))⁻¹ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hR).2
      (by simpa using hLarge)) (by positivity)
    _ = _ := one_mul _
  have hMore : (R^(2*(m+2)))⁻¹ ≤ (R^(m+1))⁻¹ := by
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOne (by omega))
  apply returnChart_recovers_of_next_order C hR ((by norm_num : (4 : ℝ) ≤ 5).trans hLarge) v m
  refine ⟨hF.trans hScale, hN.trans ?_, hW.trans hMore⟩
  exact (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 5) (by positivity)).trans hScale

end QG.Scalar.Barriers
