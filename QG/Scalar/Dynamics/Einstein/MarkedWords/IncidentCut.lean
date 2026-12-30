import QG.Scalar.Dynamics.Einstein.MarkedWords.EndpointSeries
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

noncomputable section

open MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private face_energy_read from QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A single energy projection on the incident sum leaves the original
weighted budget on the remaining dyads. Each remaining dyad is large
enough to pay the requested length. -/
theorem IncidentSeries.cut {c : Constants} (R : ShiftRows c) {K p η : ℝ}
    (hK : 1 ≤ K) (hp : 1 ≤ p) (he : 0 < η) :
    ∃ q ≥ (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ L ≥ (1 : ℝ), ∀ {v : completedHilbert.E} {P : ℝ},
      0 ≤ P → ‖v‖ ≤ L^(-η)*P → R.IncidentSeries p K v P →
      ∃ (u : completedHilbert.E) (z : ℕ → completedHilbert.E),
        (base c).F.energy.graphBound p u (C*P) ∧ HasSum z (v-u) ∧
        (∀ j, R.Under (K*r j) (z j)) ∧ DyadicBudget p z P ∧
        ∀ j, z j ≠ 0 → L ≤ r j^q := by
  obtain ⟨M, hM, caps⟩ := R.under_clipped_caps hK
  have hp₀ := zero_lt_one.trans_le hp
  have hM₀ := zero_le_one.trans hM
  let q := (5/3 : ℝ)*(p/η)
  let C := (1+M)^p
  have hC : 1 ≤ C := Real.one_le_rpow (by linarith only [hM]) hp₀.le
  refine ⟨q, mul_nonneg (by norm_num) (div_nonneg hp₀.le he.le), C, hC, ?_⟩
  intro L hL v P _ hNorm hIncident
  obtain ⟨w, hs, hUnder, hBudget⟩ := hIncident
  let E : Spectrum completedHilbert := (base c).F.energy
  let A := M*L^(η/p)
  let u := E.P (Iic A) v
  let z (j : ℕ) := E.P (Ioi A) (w j)
  have hL₀ := zero_lt_one.trans_le hL
  have hAPos : 0 ≤ A := mul_nonneg hM₀ (Real.rpow_nonneg hL₀.le _)
  have huFix : E.P (Iic A) u = u := by
    change (E.P (Iic A) * E.P (Iic A)) v = E.P (Iic A) v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hE : E.nonnegative := (elementaryBoundary c).free.positive
  obtain ⟨y, hy, hyNorm⟩ := reached_wait_capped_power E hE hAPos hp₀.le huFix
  have hScale : (1+A)^p ≤ C*L^η := calc
    _ ≤ ((1+M)*L^(η/p))^p := by
      apply Real.rpow_le_rpow (by positivity) _ hp₀.le
      have hLength := Real.one_le_rpow hL (div_nonneg he.le hp₀.le)
      dsimp only [A]
      linarith only [hLength, add_mul 1 M (L^(η/p)), one_mul (L^(η/p))]
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hL₀.le _), ← Real.rpow_mul hL₀.le,
        show η/p*p = η by field_simp [hp₀.ne']]
  have huGraph : E.graphBound p u (C*P) := by
    refine ⟨y, hy, hyNorm.trans ?_⟩
    calc
      _ ≤ (C*L^η)*‖u‖ := mul_le_mul_of_nonneg_right hScale (norm_nonneg _)
      _ ≤ (C*L^η)*(L^(-η)*P) := mul_le_mul_of_nonneg_left
        (((fromSpectral E).contract measurableSet_Iic v).trans hNorm) (by positivity)
      _ = C*P := by
        rw [mul_assoc, ← mul_assoc (L^η), ← Real.rpow_add hL₀, add_neg_cancel,
          Real.rpow_zero, one_mul]
  have hSplit (x : completedHilbert.E) : E.P (Iic A) x + E.P (Ioi A) x = x := by
    simpa only [compl_Iic] using outer_projection_compl E (measurableSet_Iic (a := A)) x
  have hzSum : HasSum z (v-u) := by
    have h := hs.mapL (E.P (Ioi A))
    have hHigh : E.P (Ioi A) v = v-u := by
      have h := congrArg (· - u) (hSplit v)
      change (u + E.P (Ioi A) v) - u = v-u at h
      rwa [add_sub_cancel_left] at h
    rwa [hHigh] at h
  have hzUnder (j : ℕ) : R.Under (K*r j) (z j) := by
    intro n
    filter_upwards [face_energy_read (c := c) (measurableSet_Ioi (a := A)) (w j) n, hUnder j n]
      with k hRead hw σ hNZ
    apply hw σ
    intro hZero
    apply hNZ
    exact (hRead σ).trans (by rw [hZero, ite_self])
  refine ⟨u, z, huGraph, hzSum, hzUnder,
    hBudget.lower (fun j => (fromSpectral E).contract measurableSet_Ioi (w j)), ?_⟩
  intro j hNZ
  have hAbove : L^(η/p) < r j^(5/3 : ℝ) := by
    by_contra! hSmall
    have hCap : E.P (Iic A) (w j) = w j :=
      (caps j (w j) (hUnder j)).1.mono (mul_le_mul_of_nonneg_left hSmall hM₀)
    have h := hSplit (w j)
    rw [hCap] at h
    exact hNZ (add_left_cancel (h.trans (add_zero (w j)).symm))
  have hj₀ : 0 ≤ r j := by unfold r; positivity
  have hPower := Real.rpow_le_rpow (Real.rpow_nonneg hL₀.le _) hAbove.le (div_nonneg hp₀.le he.le)
  rw [← Real.rpow_mul hL₀.le, ← Real.rpow_mul hj₀,
    show (η/p)*(p/η) = 1 by field_simp [hp₀.ne', he.ne'], Real.rpow_one] at hPower
  exact hPower

end QG.Scalar.Dynamics.Radiation.ShiftRows
