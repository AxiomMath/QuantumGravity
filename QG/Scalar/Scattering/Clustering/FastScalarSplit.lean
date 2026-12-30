import QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPhysical

/-! Pointwise gap bounds for the tensor-first scalar incident split. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Fields

open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters

/-- The scalar incident vertex divided by the difference-frequency gap
has both the geometric mean bound and the incident-momentum bound. -/
theorem fastScalar_split_price (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (z : Space3 × Space3), z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 →
      ∀ i j : Axis,
        let m := ‖rareReturn_scalarSplitVertex c z i j / (rareSplitGap z : ℂ)‖
        let R := ‖z.1‖
        let v := ‖z.2‖
        let w := ‖z.1 + z.2‖
        m ≤ C * Real.sqrt (v * w) / (R * Real.sqrt R) ∧
          m ≤ C * w / (R * Real.sqrt R) := by
  let B : ℝ := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)
  let K := c.hbar * (|-c.kappa * Real.sqrt c.hbar| / B)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg c.quantum.le (div_nonneg (abs_nonneg _) hB.le)
  have hKOne : K ≤ 1 + K := le_add_of_nonneg_left zero_le_one
  refine ⟨8 * (1 + K), by positivity, ?_⟩
  intro z hz hp hl i j m R v w
  let S := R + v + w
  let δ := rareSplitGap z
  let Q := TTproject z.1 (Matrix.of fun a b => (z.1 + z.2) a * (z.1 + z.2) b) i j
  let r := Real.sqrt R
  let a := Real.sqrt v
  let b := Real.sqrt w
  let D := r * a * b
  have hR : 0 < R := norm_pos_iff.mpr hz
  have hv : 0 < v := norm_pos_iff.mpr hp
  have hw : 0 < w := norm_pos_iff.mpr hl
  have hS : 0 < S := by dsimp only [S]; positivity
  have hr : 0 < r := Real.sqrt_pos.2 hR
  have ha : 0 < a := Real.sqrt_pos.2 hv
  have hb : 0 < b := Real.sqrt_pos.2 hw
  have hD : 0 < D := by dsimp only [D]; positivity
  have hRr : 0 < R * r := mul_pos hR hr
  have hfactor : 1 - R / S - (v - w) / S = 2 * w / S := by
    field_simp [hS.ne']
    dsimp only [S]
    ring
  have hRoot : Real.sqrt (R * v * w) = D := by
    rw [Real.sqrt_mul (mul_nonneg hR.le hv.le) w, Real.sqrt_mul hR.le v]
  have hPrefactor : ‖rarePairPrefactor c z i j‖ =
      (|-c.kappa * Real.sqrt c.hbar| / B) * |Q| / D := by
    change ‖(((-c.kappa * Real.sqrt c.hbar * Q) /
      (B * Real.sqrt (R * v * w)) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, hRoot, abs_div, abs_mul, abs_of_pos (mul_pos hB hD)]
    field_simp [hB.ne', hD.ne']
  have hCoefficient : m = K * |Q / δ| * (2 * w / S) / D := by
    change ‖(((c.hbar : ℂ) * rarePairPrefactor c z i j) *
      ((1 - R / S - (v - w) / S : ℝ) : ℂ)) / (δ : ℂ)‖ = _
    simp only [hfactor, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos c.quantum, hPrefactor, abs_div, abs_of_pos hw, abs_of_pos hS, K]
    ring
  have hRootVW : Real.sqrt (v * w) = a * b := Real.sqrt_mul hv.le w
  have hA : a * a = v := Real.mul_self_sqrt hv.le
  have hBb : b * b = w := Real.mul_self_sqrt hw.le
  have hVW : v * w = (a * b) * (a * b) := by
    rw [← hA, ← hBb]
    ring
  -- The transverse rank-one form cancels the gap in the geometric bound.
  have hTT : |Q / δ| ≤ 2 * (v / R) * S := rare_tt_div_gap_le z.1 z.2 hz i j
  have hGeometric : m ≤ 4 * K * Real.sqrt (v * w) / (R * r) := by
    calc
      m = K * |Q / δ| * (2 * w / S) / D := hCoefficient
      _ ≤ K * (2 * (v / R) * S) * (2 * w / S) / D := by gcongr
      _ = 4 * K * (v * w) / (R * D) := by field_simp [hS.ne']; ring
      _ = 4 * K * Real.sqrt (v * w) / (R * r) := by
        rw [hRootVW, hVW]
        dsimp only [D]
        field_simp
  constructor
  · exact hGeometric.trans (by gcongr; linarith only [hKOne, hK])
  by_cases hnear : v ≤ 2 * w
  · have hRootNear : Real.sqrt (v * w) ≤ 2 * w := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * w by positivity)]
      apply Real.sqrt_le_sqrt
      nlinarith only [mul_le_mul_of_nonneg_right hnear hw.le, sq_nonneg w]
    calc
      m ≤ 4 * K * Real.sqrt (v * w) / (R * r) := hGeometric
      _ ≤ 4 * K * (2 * w) / (R * r) := by gcongr
      _ ≤ 8 * (1 + K) * w / (R * r) := by
        apply div_le_div_of_nonneg_right _ hRr.le
        nlinarith only [hw.le]
  -- A short incident leg gives a gap comparable to the scalar daughter.
  · have hfar : 2 * w < v := lt_of_not_ge hnear
    have hgap : v / 2 ≤ δ := by
      change v / 2 ≤ R + v - w
      linarith only [hR.le, hfar]
    have hδ : 0 < δ := (half_pos hv).trans_le hgap
    have hFarTT : |Q / δ| ≤ 4 * w := by
      rw [abs_div, abs_of_pos hδ]
      apply (div_le_iff₀ hδ).mpr
      have hQ : |Q| ≤ 2 * w ^ 2 := rare_tt_abs_le z.1 (z.1 + z.2) hz i j
      exact hQ.trans (by
        have hW : w ≤ δ := by linarith only [hgap, hfar]
        nlinarith only [mul_le_mul_of_nonneg_left hW hw.le, mul_nonneg hw.le hδ.le])
    have hFactorLe : 2 * w / S ≤ 2 * w / R :=
      div_le_div_of_nonneg_left (by positivity) hR (by dsimp only [S]; linarith)
    have hDLe : r * w ≤ D := by
      have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith only [hw.le, hfar])
      dsimp only [D]
      rw [mul_assoc, ← hBb]
      gcongr
    calc
      m = K * |Q / δ| * (2 * w / S) / D := hCoefficient
      _ ≤ K * (4 * w) * (2 * w / R) / (r * w) := by gcongr
      _ = 8 * K * w / (R * r) := by field_simp; ring
      _ ≤ 8 * (1 + K) * w / (R * r) := by gcongr

/-- The physical Wick-shell expression has the same two bounds on the
tensor-first scalar incident plane. -/
theorem fastScalar_physical_split_price (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (z : Space3 × Space3), z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 →
      ∀ i j : Axis,
        let m := ‖relativeEntry_wickShell_physicalVertex c (tt i j) sc sc (wickVertexPlane z) /
          (rareSplitGap z : ℂ)‖
        let R := ‖z.1‖
        let v := ‖z.2‖
        let w := ‖z.1 + z.2‖
        m ≤ C * Real.sqrt (v * w) / (R * Real.sqrt R) ∧
          m ≤ C * w / (R * Real.sqrt R) := by
  obtain ⟨C, hC, hprice⟩ := fastScalar_split_price c
  refine ⟨C, hC, ?_⟩
  intro z hz hp hl i j
  simpa only [relativeEntry_wickShell_physicalScalarIncident_plane c z i j hz] using
    hprice z hz hp hl i j

end QG.Scalar.Scattering
