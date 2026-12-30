import QG.Scalar.Measurements.Survey.Estimation.PilotTotal
import QG.Scalar.Measurements.Survey.Apparatus.PilotPriceMixture
import QG.Scalar.Measurements.NullFaces.Operators.FaceEntrancePrice

/-! The completed adaptive pilot and the final phase mixture read the same energy projections. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotTree (childEquiv histories restrictRecord)
open QG.Scalar.Laboratory.NativePilotAdmission
open private final_stage from QG.Scalar.Measurements.Survey.Estimation.PilotTotal
open private histories_six from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree
open private column_parseval from QG.Scalar.Measurements.Survey.Apparatus.NativePilotFourier
open private sectorUnitary from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant
open private pullOp_eq_oneKraus oneKraus_comp_mul from QG.Scalar.Measurements.Survey.Apparatus.NativePilotBranches

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}

private theorem wait_projected_norm {s : Set ℝ} (hs : MeasurableSet s) (t : ℝ) (v : x.H.E) :
    ‖x.D.energy.P s (x.wait t v)‖ ^ 2 = ‖x.D.energy.P s v‖ ^ 2 := by
  have h : x.D.energy.law (x.wait t v) = x.D.energy.law v := by
    rw [show x.wait t v = QG.Oscillator.waitUnitary c.hbar x.D.energy t v from by
      rw [QG.Oscillator.waitUnitary_apply]
      exact x.D.wait t _, QG.Scalar.Integration.spectral_wait_law]
  rw [← x.D.energy.mass _ _ hs, ← x.D.energy.mass _ _ hs, h]

private theorem arm_projected_squares (a : Arm w L) (B : Op x.H) (v : x.H.E) :
    (∑ m ∈ Finset.range a.P, ‖B (a.branch m v)‖ ^ 2) =
      ∑ j, a.weights j ^ 2 * ‖B (a.U j (L * a.stop) v)‖ ^ 2 := by
  let q (j : Fin a.P) : x.H.E := ((a.weights j / Real.sqrt a.P : ℝ) : ℂ) • B (a.U j (L * a.stop) v)
  rw [← Fin.sum_univ_eq_sum_range]
  let fourier (m j : Fin a.P) := cis (-2 * Real.pi * m.val * j.val / a.P)
  have h (m : Fin a.P) : B (a.branch m.val v) = ∑ j, fourier m j • q j := by
    rw [← NativePilot.armBranch_actual]
    simp only [NativePilot.armBranch, ite_eq_left m.isLt, sum_apply, smul_apply,
      map_sum, map_smul, q, fourier, smul_smul, mul_comm (cis _)]
    rfl
  have hParseval : (∑ m, ‖∑ j, fourier m j • q j‖ ^ 2) = a.P * ∑ j, ‖q j‖ ^ 2 :=
    column_parseval (K := x.H) q
  simp only [h, hParseval, q, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg a.P), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [(Nat.cast_ne_zero.mpr a.levels_positive.ne' : (a.P : ℝ) ≠ 0)]

private theorem branch_projected_squares (i : Fin 6) (r : Record) (B : Op x.H) (v : x.H.E) :
    (∑ m : Fin (PilotAdmission.resultCount T i r), ‖B (PilotAdmission.branch T i r m.val v)‖ ^ 2) =
      ∑ j, (T.arms i r).weights j ^ 2 *
        ‖B (sectorUnitary T i r j (L * (T.arms i r).stop) v)‖ ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => ‖B (PilotAdmission.branch T i r m v)‖ ^ 2)]
  by_cases h : T.authorized i r
  · simpa only [PilotAdmission.resultCount, PilotAdmission.branch, sectorUnitary, ite_eq_left h]
      using arm_projected_squares (T.arms i r) B v
  · simp only [PilotAdmission.resultCount, PilotAdmission.branch, sectorUnitary, ite_eq_right h,
      Finset.sum_range_one, ite_true, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, ← Finset.sum_mul, (T.arms i r).normalized.1,
      one_mul, mul_sub]

private theorem outcome_projected_squares {s : Set ℝ} (hs : MeasurableSet s) (v : x.H.E) :
    (∑ r ∈ T.records, ‖x.D.energy.P s (T.outcome r v)‖ ^ 2) =
      ∑ r ∈ histories T 5, ∑ j, (T.arms 5 r).weights j ^ 2 *
        ‖x.D.energy.P s (sectorUnitary T 5 r j (L * (T.arms 5 r).stop) (T.prior r 5 v))‖ ^ 2 := by
  rw [← histories_six T, ← Finset.sum_coe_sort]
  erw [← (childEquiv T 5).sum_comp
    (fun q : ↥(histories T 6) => ‖x.D.energy.P s (T.outcome q.val v)‖ ^ 2), Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (histories T 5)]
  apply Finset.sum_congr rfl
  intro r _
  rw [← branch_projected_squares 5 r.val (x.D.energy.P s) (T.prior r.val 5 v)]
  apply Finset.sum_congr rfl
  intro m _
  rw [final_stage r m, mul_apply_eq_comp, mul_apply_eq_comp]
  exact wait_projected_norm hs _ _

/-- On every measurable energy cut, the canonical terminal Kraus column gives
exactly the final common-stop sector mixture. The sum retains veto outcomes. -/
theorem pilotTerminal_projection_pull (T : PilotPlan w P N L C)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∑ r ∈ T.records, oneKraus (T.outcome r) (x.D.energy.P s)) =
      ∑ r ∈ T.records.image (fun r => prefixRecord r 5), ∑ j,
        (T.arms 5 r).weights j ^ 2 • pilotPowerPrefix T 5 r j (L * (T.arms 5 r).stop) (x.D.energy.P s) := by
  have hPrefix (r : Record) (j : Fin (T.arms 5 r).P) :
      pilotPowerPrefix T 5 r j (L * (T.arms 5 r).stop) =
        oneKraus (unitaryOp (sectorUnitary T 5 r j (L * (T.arms 5 r).stop)) * T.prior r 5) := by
    unfold pilotPowerPrefix
    rw [pullOp_eq_oneKraus, oneKraus_comp_mul]
    rfl
  simp_rw [hPrefix]
  apply operatorDiag
  intro v
  have hCut (u : x.H.E) : ⟪u, x.D.energy.P s u⟫_ℂ = (‖x.D.energy.P s u‖ ^ 2 : ℝ) := by
    change ⟪u, (fromSpectral x.D.energy).P s u⟫_ℂ = _
    rw [← (fromSpectral x.D.energy).self hs, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  simp only [sum_apply, inner_sum, smul_apply, ← Complex.coe_smul, inner_smul_right, oneKraus,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, mul_apply_eq_comp, hCut,
    unitaryOp, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (outcome_projected_squares (T := T) hs v)

end QG.Scalar.Measurements.Stations
