import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionHighSlots

/-! The labelled-slot estimate cancels the incoming and outgoing Bose
factors on the original Fock collision rows. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral
open QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredConversionGate QG.Scalar.Integration.RegisteredSplitting

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private positionHighRegion positionHighRegion_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNormHigh
open private position_spectral_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNorm

private theorem position_high_labels_eq (c : Constants) (j : ℕ) {n : ℕ} (k : Shell n) :
    (positionHighLabels (positionHighRegion c j) k).card =
      (highLegCount c (r j)).value n k := by
  rw [highLegCount_value]
  simp only [positionHighLabels, positionHighRegion, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, mem_ofPred_eq]
  congr 2

theorem position_high_cut_column_bound (c : Constants) (j : ℕ) {h s : ℕ} (v : completedHilbert.E) :
    let m := (r j) ^ (1 / 32 : ℝ)
    let A := positionHighSlots_measurable (positionHighRegion_measurable c j) (Fin.castAddEmb s)
    let u := hardFockColumn (completedSectors.fock c.hbar) (h+s) (sharpPositionHighCut c j v)
    Real.sqrt (((h+s).factorial : ℝ)/s.factorial) * ‖hardModeCut A u‖ ≤
      Real.sqrt (m^h) * ‖u‖ := by
  intro m A u
  let F := completedSectors.fock c.hbar
  let Q := sharpPositionHighCut c j
  have hCap : ∀ᵐ p ∂dm (h+s), m < (positionHighLabels (positionHighRegion c j) p.1).card → u p = 0 := by
    have hE := (highLegCount c (r j)).spectral_event completedSectors (Iic m) measurableSet_Iic (h+s) v
    have hW := (Measure.quasiMeasurePreserving_fst
      (ν := (Measure.count : Measure (Spins (h+s))))).ae hE
    filter_upwards [hardFockColumn_ae F (h+s) (Q v), hW] with p hp hWave hToo
    rw [position_high_labels_eq c j p.1] at hToo
    have he : completedSectors.wave (h+s) (Q v) p.1 =
        if (highLegCount c (r j)).value (h+s) p.1 ∈ Iic m
        then completedSectors.wave (h+s) v p.1 else 0 := hWave
    change u p = 0
    rw [hp]
    change completedSectors.wave (h+s) (Q v) p.1 p.2 = 0
    have hFail : (highLegCount c (r j)).value (h+s) p.1 ∉ Iic m := not_le_of_gt hToo
    rw [he, ite_eq_right hFail, Pi.zero_apply]
  have hSq := position_high_slots_sq_le (positionHighRegion_measurable c j) (Fin.castAddEmb s)
    u (hardFockColumn_bose F (h+s) (Q v)) hCap
  have hFactor : (((h+s).factorial : ℕ) : ℝ) / s.factorial = ((h+s).descFactorial h : ℝ) := by
    apply (div_eq_iff (by positivity : (s.factorial : ℝ) ≠ 0)).mpr
    rw [mul_comm, ← Nat.cast_mul]
    have hh := Nat.factorial_mul_descFactorial (Nat.le_add_right h s)
    rw [Nat.add_sub_cancel_left] at hh
    exact_mod_cast hh.symm
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, hFactor, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (pow_nonneg (Real.rpow_nonneg (by unfold r; positivity) _) _)]
  exact hSq

/-- The usual `1 → o` normalization for a fixed spectator count `s`. -/
def positionConversionCoefficient (o s : ℕ) : ℝ :=
  Real.sqrt (((1+s).factorial : ℝ)/s.factorial) *
    Real.sqrt (((o+s).factorial : ℝ)/s.factorial) / Real.sqrt o.factorial

/-- A single Bose collision, against two high-count capped Fock columns. -/
theorem position_high_row_inner (c : Constants) (j o s : ℕ)
    (T : Lp ℂ 2 (dm (1+s)) →L[ℂ] Lp ℂ 2 (dm (o+s))) {L : ℝ}
    (hL : 0 ≤ L) (hT : ‖T‖ ≤ L)
    (hIn : ∀ u, T (hardModeCut (positionHighSlots_measurable (positionHighRegion_measurable c j)
      (Fin.castAddEmb s)) u) = T u)
    (hOut : ∀ u, hardModeCut (positionHighSlots_measurable (positionHighRegion_measurable c j)
      (Fin.castAddEmb s)) (T u) = T u)
    (u v : completedHilbert.E) :
    let F := completedSectors.fock c.hbar
    let Q := sharpPositionHighCut c j
    let m := (r j) ^ (1 / 32 : ℝ)
    let R := positionConversionCoefficient o s • hardFockCollision F T
    ‖⟪Q u, R (Q v)⟫_ℂ‖ ≤
      (L * Real.sqrt (m^1) * Real.sqrt (m^o) / Real.sqrt o.factorial) *
      (‖hardFockColumn F (o+s) (Q u)‖ * ‖hardFockColumn F (1+s) (Q v)‖) := by
  intro F Q m R
  let D := hardModeCut (positionHighSlots_measurable (positionHighRegion_measurable c j)
    (Fin.castAddEmb s : Fin 1 ↪ Fin (1+s)))
  let E := hardModeCut (positionHighSlots_measurable (positionHighRegion_measurable c j)
    (Fin.castAddEmb s : Fin o ↪ Fin (o+s)))
  let x := hardFockColumn F (1+s) (Q v)
  let y := hardFockColumn F (o+s) (Q u)
  have hSelf : E.adjoint = E := (hardModeCut_selfAdjoint _).adjoint_eq
  have he : ⟪y, T x⟫_ℂ = ⟪E y, T (D x)⟫_ℂ := by
    have hOut' : E (T (D x)) = T (D x) := hOut _
    have hIn' : T (D x) = T x := hIn _
    rw [← hSelf, E.adjoint_inner_left, hOut', hIn']
  have hNorm : ‖⟪E y, T (D x)⟫_ℂ‖ ≤ ‖E y‖ * (L * ‖D x‖) :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT _) (norm_nonneg _))
  have hCoeff : 0 ≤ positionConversionCoefficient o s := by unfold positionConversionCoefficient; positivity
  have h₁ : Real.sqrt (((1+s).factorial : ℝ)/s.factorial) * ‖D x‖ ≤
      Real.sqrt (m^1) * ‖x‖ := position_high_cut_column_bound c j v
  have h₂ : Real.sqrt (((o+s).factorial : ℝ)/s.factorial) * ‖E y‖ ≤
      Real.sqrt (m^o) * ‖y‖ := position_high_cut_column_bound c j u
  change ‖⟪Q u, (positionConversionCoefficient o s : ℂ) •
    (hardFockColumn F (o+s)).adjoint (T x)⟫_ℂ‖ ≤ _
  rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hCoeff]
  change positionConversionCoefficient o s * ‖⟪y,T x⟫_ℂ‖ ≤ _
  rw [he]
  apply (mul_le_mul_of_nonneg_left hNorm hCoeff).trans
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h' := mul_le_mul_of_nonneg_left h (div_nonneg hL (Real.sqrt_nonneg (o.factorial : ℝ)))
  unfold positionConversionCoefficient
  convert h' using 1 <;> ring

end QG.Scalar.Dynamics.Radiation
