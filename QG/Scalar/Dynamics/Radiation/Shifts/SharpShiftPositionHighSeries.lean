import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionHighRows

/-! Orthogonal sector summation leaves the row price uniform in the
number of permitted spectator sectors. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral
open QG.Scalar.Scattering QG.Scalar.Integration.RegisteredConversionGate

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private positionHighRegion_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNormHigh
open private position_spectral_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNorm

private theorem position_fock_columns_sq (c : Constants) (I : Finset ℕ) (h : ℕ)
    (v : completedHilbert.E) :
    ∑ s ∈ I, ‖hardFockColumn (completedSectors.fock c.hbar) (h+s) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let F := completedSectors.fock c.hbar
  let e : ℕ ↪ ℕ := ⟨(h+·), fun _ _ hEq => Nat.add_left_cancel hEq⟩
  calc
    _ = ∑ s ∈ I.map e, ‖hardFockColumn F s v‖ ^ 2 := (Finset.sum_map I e _).symm
    _ ≤ _ := by
      simp_rw [hardFockColumn_norm_sq]
      rw [← (fock_sector_diagonal_hasSum F v).tsum_eq]
      exact (fock_sector_diagonal_hasSum F v).summable.sum_le_tsum _ (fun n _ => sectorInner_diag_nonneg _)

/-- The literal finite sum retains the normalized collision price,
independently of the spectator cutoff. -/
theorem position_high_rows_norm (c : Constants) (j o : ℕ) (I : Finset ℕ)
    (T : ∀ s, Lp ℂ 2 (dm (1+s)) →L[ℂ] Lp ℂ 2 (dm (o+s))) {L : ℝ}
    (hL : 0 ≤ L) (hT : ∀ s ∈ I, ‖T s‖ ≤ L)
    (hIn : ∀ s ∈ I, ∀ u, T s (hardModeCut (positionHighSlots_measurable (positionHighRegion_measurable c j)
      (Fin.castAddEmb s)) u) = T s u)
    (hOut : ∀ s ∈ I, ∀ u, hardModeCut (positionHighSlots_measurable (positionHighRegion_measurable c j)
      (Fin.castAddEmb s)) (T s u) = T s u) :
    let F := completedSectors.fock c.hbar
    let Q := sharpPositionHighCut c j
    let m := (r j) ^ (1 / 32 : ℝ)
    ‖Q * (∑ s ∈ I, positionConversionCoefficient o s • hardFockCollision F (T s)) * Q‖ ≤
      L * Real.sqrt (m^1) * Real.sqrt (m^o) / Real.sqrt o.factorial := by
  intro F Q m
  let C := L * Real.sqrt (m^1) * Real.sqrt (m^o) / Real.sqrt o.factorial
  let K := ∑ s ∈ I, positionConversionCoefficient o s • hardFockCollision F (T s)
  have hQ : ‖Q‖ ≤ 1 :=
    position_spectral_projection_norm ((highLegCount c (r j)).spectral completedSectors) measurableSet_Iic
  have hSelf : Q.adjoint = Q :=
    (((highLegCount c (r j)).spectral completedSectors).symm _ measurableSet_Iic).adjoint_eq
  have hC : 0 ≤ C := by unfold C; positivity
  change ‖Q * K * Q‖ ≤ C
  apply opNorm_le_bound _ hC
  intro v
  let z := (Q * K * Q) v
  let x (s : ℕ) := ‖hardFockColumn F (1+s) (Q v)‖
  have hTest (w : completedHilbert.E) : ‖⟪w, z⟫_ℂ‖ ≤ (C * ‖v‖) * ‖w‖ := by
    let y (s : ℕ) := ‖hardFockColumn F (o+s) (Q w)‖
    have hS (h : ℕ) (u : completedHilbert.E) :
        Real.sqrt (∑ s ∈ I, ‖hardFockColumn F (h+s) (Q u)‖ ^ 2) ≤ ‖u‖ := by
      have hs := Real.sqrt_le_sqrt (position_fock_columns_sq c I h (Q u))
      rw [Real.sqrt_sq (norm_nonneg _)] at hs
      exact hs.trans (by simpa only [one_mul] using Q.le_of_opNorm_le hQ u)
    let b (s : ℕ) := ⟪Q w, (positionConversionCoefficient o s • hardFockCollision F (T s)) (Q v)⟫_ℂ
    have he : ⟪w, z⟫_ℂ = ∑ s ∈ I, b s := by
      change ⟪w, Q (K (Q v))⟫_ℂ = _
      rw [← Q.adjoint_inner_left, hSelf]
      simp only [K, b, _root_.sum_apply, inner_sum]
    rw [he]
    calc
      _ ≤ ∑ s ∈ I, C * (y s * x s) := norm_sum_le_of_le _ fun s hs =>
        position_high_row_inner c j o s (T s) hL (hT s hs) (hIn s hs) (hOut s hs) w v
      _ = C * ∑ s ∈ I, y s * x s := (Finset.mul_sum ..).symm
      _ ≤ C * (Real.sqrt (∑ s ∈ I, y s ^ 2) * Real.sqrt (∑ s ∈ I, x s ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt I y x) hC
      _ ≤ C * (‖w‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hS o w) (hS 1 v) (Real.sqrt_nonneg _) (norm_nonneg _)) hC
      _ = _ := by ring
  change ‖z‖ ≤ C * ‖v‖
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · have h := hTest z
    rw [inner_self_eq_norm_sq_to_K] at h
    have hSq : ‖z‖ ^ 2 ≤ (C * ‖v‖) * ‖z‖ := by simpa using h
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hSq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

end QG.Scalar.Dynamics.Radiation
