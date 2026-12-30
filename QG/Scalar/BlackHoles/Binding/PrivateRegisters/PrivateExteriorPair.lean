import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedExteriorPrice

/-! The exterior bound after adding a required marker and an optional first marker. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Laboratory
open scoped Classical

namespace QG.Scalar.Binding.PrivateExteriorPair

open QG.Canonical.ReserveFibre (symmetrization)
open MovingBlockSymmetrization (assemble)
open PressureFillingOccupationLocalization (read read_norm test)
open private append_ae from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOrderedAppend
open private oneDateSymmetrize_congr from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedPositionRead

private theorem read_le {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (n : ℕ) (v : x.H.E) : ‖read x hℓ n v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using (ContinuousLinearMap.le_opNorm (read x hℓ n) v).trans
    (mul_le_mul_of_nonneg_right (read_norm x hℓ n) (norm_nonneg v))

private theorem append_test {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ)
    {m : ℕ} {B : ℝ} (hB : symmetrization m 0 3 ≤ B) (v marker w : x.H.E)
    {g : Sector 3} (hUnit : ‖marker‖ = 1) (hg : x.F.wave 3 marker =ᵐ[volume] g)
    (hw : x.F.wave (m+3) w =ᵐ[volume] assemble (n := m) (h := 0) (l := 3)
      (addSlot (x.F.wave m v) g)) :
    ‖test x hℓ r (m+3) w‖ ≤ B * (‖test x hℓ r m v‖ + ‖v‖ * ‖test x hℓ r 3 marker‖) := by
  have hw' : x.F.wave (m+3) w =ᵐ[volume] assemble (n := m) (h := 0) (l := 3)
      (addSlot (x.F.wave m v) (x.F.wave 3 marker)) :=
    hw.trans ((oneDateSymmetrize_congr (append_ae EventuallyEq.rfl hg.symm)).const_smul _)
  have hMarker : ‖read x hℓ 3 marker‖ ≤ 1 := (read_le x hℓ 3 marker).trans_eq hUnit
  have hSym : 0 ≤ symmetrization m 0 3 := Real.sqrt_nonneg _
  calc
    _ ≤ symmetrization m 0 3 * (‖test x hℓ r m v‖ * ‖read x hℓ 3 marker‖ +
        ‖read x hℓ m v‖ * ‖test x hℓ r 3 marker‖) := oneDateMarked_test x hℓ r v marker w hw'
    _ ≤ symmetrization m 0 3 * (‖test x hℓ r m v‖ + ‖v‖ * ‖test x hℓ r 3 marker‖) := by
      apply mul_le_mul_of_nonneg_left _ hSym
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right (read_le x hℓ m v) (norm_nonneg _))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hMarker (norm_nonneg (test x hℓ r m v))
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)

/-- The two successive three-leg symmetrizations cost at most eight powers
of the cell scale, including the case where the first marker is absent. -/
theorem exterior {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ)
    {a C : ℝ} {n l : ℕ} {g g' : Sector 3}
    (ha : 1 ≤ a) (hC : 1 ≤ C) (hn : (n : ℝ) ≤ C * a ^ 2) (N : ℕ)
    (u z v w y : x.H.E)
    (hzUnit : ‖z‖ = 1) (hwUnit : ‖w‖ = 1)
    (huTail : ‖test x hℓ r n u‖ ≤ C / a ^ (N+8) * ‖u‖)
    (hzTail : ‖test x hℓ r 3 z‖ ≤ C / a ^ (N+8))
    (hwTail : ‖test x hℓ r 3 w‖ ≤ C / a ^ (N+8))
    (hvNorm : ‖v‖ = ‖u‖)
    (hl : (l = 0 ∧ v = u) ∨
      (l = 3 ∧ x.F.wave (n+3) v =ᵐ[volume] assemble (n := n) (h := 0) (l := 3)
        (addSlot (x.F.wave n u) g)))
    (hz : x.F.wave 3 z =ᵐ[volume] g) (hw : x.F.wave 3 w =ᵐ[volume] g')
    (hy : x.F.wave (n+l+3) y =ᵐ[volume] assemble (n := n+l) (h := 0) (l := 3)
      (addSlot (x.F.wave (n+l) v) g')) :
    ‖test x hℓ r (n+l+3) y‖ ≤ (3*C*(C+6)^4) / a ^ N * ‖u‖ := by
  let B := (C + 6) ^ 2 * a ^ 4
  let E := C / a ^ (N+8)
  have haPos : 0 < a := zero_lt_one.trans_le ha
  have hCPos : 0 < C := zero_lt_one.trans_le hC
  have hE : 0 ≤ E := div_nonneg hCPos.le (pow_nonneg haPos.le _)
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : 1 ≤ C + 6)) (one_le_pow₀ ha)
  have hFactor (m : ℕ) (hm : m ≤ n + 3) : symmetrization m 0 3 ≤ B := by
    have hA2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
    have hM : (m : ℝ) + 3 ≤ (C + 6) * a ^ 2 := calc
      _ ≤ (n : ℝ) + 6 := by exact_mod_cast (show m + 3 ≤ n + 6 by omega)
      _ ≤ C * a ^ 2 + 6 * a ^ 2 := add_le_add hn (by linarith only [hA2])
      _ = _ := by ring
    calc
      _ ≤ ((m : ℝ) + 3) ^ 2 := oneDateMarked_factor_le m
      _ ≤ ((C + 6) * a ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hM 2
      _ = B := by dsimp only [B]; ring
  have hlBound : l ≤ 3 := by
    rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hFirst : ‖test x hℓ r (n+l) v‖ ≤ (2 * B) * (E * ‖u‖) := by
    rcases hl with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · rw [Nat.add_zero, hv]
      exact huTail.trans (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (show 1 ≤ 2 * B by linarith) (mul_nonneg hE (norm_nonneg u)))
    · calc
        _ ≤ B * (‖test x hℓ r n u‖ + ‖u‖ * ‖test x hℓ r 3 z‖) :=
          append_test x hℓ r (hFactor n (by omega)) u z v hzUnit hz hv
        _ ≤ B * (E * ‖u‖ + ‖u‖ * E) := mul_le_mul_of_nonneg_left
          (add_le_add huTail (mul_le_mul_of_nonneg_left hzTail (norm_nonneg u))) (zero_le_one.trans hB)
        _ = _ := by ring
  have hSum : ‖test x hℓ r (n+l) v‖ + ‖v‖ * ‖test x hℓ r 3 w‖ ≤
      (3 * B) * (E * ‖u‖) := calc
    _ ≤ (2 * B) * (E * ‖u‖) + ‖u‖ * E := by
      rw [hvNorm]
      exact add_le_add hFirst (mul_le_mul_of_nonneg_left hwTail (norm_nonneg u))
    _ = (2 * B + 1) * (E * ‖u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hB]) (mul_nonneg hE (norm_nonneg u))
  calc
    _ ≤ B * (‖test x hℓ r (n+l) v‖ + ‖v‖ * ‖test x hℓ r 3 w‖) :=
      append_test x hℓ r (hFactor (n+l) (by omega)) v w y hwUnit hw hy
    _ ≤ B * ((3 * B) * (E * ‖u‖)) := mul_le_mul_of_nonneg_left hSum (zero_le_one.trans hB)
    _ = _ := by
      dsimp only [B, E]
      rw [pow_add a N 8]
      field_simp [haPos.ne']


end QG.Scalar.Binding.PrivateExteriorPair
