import QG.Canonical.BlackHoles.IncidentCalibration

/-! Recovery on the released input coordinates and on occupied columns. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.IncidentCalibration
open QG.ScalarModel.BH (Barrier Radius Letters ordinary)

namespace QG.Scalar.Barriers

/-- The norm of an adjoint error is bounded by the corresponding
reapplied error, including the component outside the isometry's range. -/
theorem adjoint_error_le_reapplied_error {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H →ₗᵢ[ℂ] K) (u : H) (out : K) :
    ‖u - U.toContinuousLinearMap.adjoint out‖ ≤ ‖U u - out‖ := by
  let L := U.toContinuousLinearMap
  have hL : L.adjoint.comp L = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self L).1 U.norm_map
  have hu : L.adjoint (U u) = u := DFunLike.congr_fun hL u
  have hNorm : ‖L.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact U.norm_toContinuousLinearMap_le
  change ‖u - L.adjoint out‖ ≤ _
  rw [show u - L.adjoint out = L.adjoint (U u - out) by rw [map_sub, hu]]
  exact (L.adjoint.le_opNorm _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hNorm (norm_nonneg (U u - out)))

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

/-- The three independently estimated defects for the actual working cut. -/
def returnChartDefectBounds {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (v : x.H.E) (m : ℕ) : Prop :=
  let P := a.released.placement R
  let stopped := f.stopped.symm v
  let returned := T.decode R t v
  let out := (P.output.square (P.working stopped)).toLp (P.output.read (P.working stopped))
  let U := a.released.whole R hR t true
  let u := C.pre returned
  ‖U u - out‖ ≤ (R^m)⁻¹ ∧
    ‖returned - T.live returned‖ ≤ (R^m)⁻¹ ∧ ‖stopped - P.working stopped‖ ≤ (R^m)⁻¹

/-- One additional inverse power absorbs both copies of the reapplied
defect and the nonlive and working-cut defects. -/
theorem returnChart_recovers_of_next_order {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (hLarge : 4 ≤ R)
    (v : x.H.E) (m : ℕ) (hDefects : returnChartDefectBounds C hR v (m+1)) :
    C.recovers hR v m := by
  let P := a.released.placement R
  let stopped := f.stopped.symm v
  let returned := T.decode R t v
  let out := (P.output.square (P.working stopped)).toLp (P.output.read (P.working stopped))
  let U := a.released.whole R hR t true
  let u := C.pre returned
  change ‖U u - out‖ ≤ (R^(m+1))⁻¹ ∧
    ‖returned - T.live returned‖ ≤ (R^(m+1))⁻¹ ∧
    ‖stopped - P.working stopped‖ ≤ (R^(m+1))⁻¹ at hDefects
  change ‖u - U.toContinuousLinearMap.adjoint out‖ +
    ‖U u - out‖ + ‖returned - T.live returned‖ + ‖stopped - P.working stopped‖ ≤ (R^m)⁻¹
  have hBudget : 4 * (R^(m+1))⁻¹ ≤ (R^m)⁻¹ := calc
    _ = (4/R) * (R^m)⁻¹ := by simp [pow_succ, div_eq_mul_inv, mul_inv_rev, mul_assoc]
    _ ≤ 1 * (R^m)⁻¹ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hR).2 (by simpa using hLarge)) (by positivity)
    _ = _ := one_mul _
  have hadj := adjoint_error_le_reapplied_error U u out
  linarith only [hadj, hDefects.1, hDefects.2.1, hDefects.2.2, hBudget]

/-- The same incident chart works on every vector of the occupied unit ball
once its three defects are uniform to all inverse powers. -/
theorem occupiedRecovery_of_defect_bounds (I : OnInputs a) (A : QG.Canonical.BH.Occupation B)
    (hDefects : ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        returnChartDefectBounds (I.chart R t) (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
          ((A.cols i R h).atTime t u) m) :
    ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        (I.chart R t).recovers (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
          ((A.cols i R h).atTime t u) m := by
  intro i m δ hδ
  filter_upwards [eventually_ge_atTop (4 : ℝ), hDefects i (m+1) δ hδ] with R hR hD
  intro h t ht u hu
  exact returnChart_recovers_of_next_order (I.chart R t)
    (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) hR _ m (hD h t ht u hu)

/-- Assemble the canonical occupied incident condition on the supplied
instrument, keeping its placement, calibration, and stopped comparison. -/
theorem onOccupation_of_defect_bounds (I : OnInputs a) (A : QG.Canonical.BH.Occupation B)
    (b : Radius) (hCal : a.released.calibrated b.b)
    (hDefects : ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        returnChartDefectBounds (I.chart R t) (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
          ((A.cols i R h).atTime t u) m)
    (hTransfers : ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        let v := (A.cols i R h).atTime t u
        a.released.transfers R (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) t v m ∧
          (t ≤ 120*R^3 → ‖ordinary x v - f.stopped.symm v‖ ≤ (R^m)⁻¹)) :
    a.onOccupation A b :=
  ⟨⟨I, occupiedRecovery_of_defect_bounds I A hDefects⟩, hCal, hTransfers⟩

end QG.Scalar.Barriers
