import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionSeries
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionPatch

/-! Finite outside-energy transfer and signed exponential propagation. -/

noncomputable section

open MeasureTheory Set NormedSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {H : Hilbert}

/-- One application of a bounded generator can increase the outside-energy
ceiling by at most `b`. The spectrum is the outside energy itself. -/
def SharpConversionTransfer (E : Spectrum H) (b : ℝ) (K : Op H) : Prop :=
  ∀ s v, E.P (Iic s) v = v → E.P (Iic (s + b)) (K v) = K v

theorem SharpConversionTransfer.smul {E : Spectrum H} {b : ℝ} {K : Op H}
    (hK : SharpConversionTransfer E b K) (z : ℂ) :
    SharpConversionTransfer E b (z • K) := by
  intro s v hv
  change E.P (Iic (s+b)) (z • K v) = z • K v
  rw [map_smul, hK s v hv]

private theorem conversion_power_cut {E : Spectrum H} {b : ℝ} {A : Op H}
    (hA : SharpConversionTransfer E b A) (k : ℕ) {s : ℝ} {v : H.E}
    (hv : E.P (Iic s) v = v) : E.P (Iic (s + b * k)) ((A ^ k) v) = (A ^ k) v := by
  induction k with
  | zero => simpa only [Nat.cast_zero, mul_zero, add_zero, pow_zero, one_apply_eq_self] using hv
  | succ k ih =>
    have hEq : s + b * (↑(k+1) : ℝ) = (s+b*k)+b := by push_cast; ring
    simpa only [hEq, pow_succ', mul_apply_eq_comp] using hA _ _ ih

/-- Spectral leakage from a fixed incident ceiling after the exponential
of a generator of bounded outside-energy transfer. -/
theorem sharp_conversion_step {E : Spectrum H} {b s : ℝ} {A : Op H}
    (hb : 0 ≤ b) (hA : SharpConversionTransfer E b A) (N : ℕ)
    {v : H.E} (hv : E.P (Iic s) v = v) :
    ‖E.P (Ioi (s + b * N)) (exp A v)‖ ≤
      ((2 : ℝ) ^ (N+1))⁻¹ * Real.exp (2 * ‖A‖) * ‖v‖ := by
  let R := E.P (Ioi (s+b*N))
  have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound R zero_le_one fun w => by
    have h : ‖R w‖ ≤ ‖w‖ := (fromSpectral E).contract (measurableSet_Ioi (a := s+b*N)) w
    rwa [one_mul]
  apply sharp_conversion_exp_tail A R hR (N+1) v
  intro k hk
  let w := (A ^ k) v
  have hW : E.P (Iic (s+b*N)) w = w := by
    have hSub : Iic (s+b*(k : ℝ)) ⊆ Iic (s+b*(N : ℝ)) :=
      Iic_subset_Iic.mpr (by gcongr; exact_mod_cast Nat.le_of_lt_succ hk)
    have h₁ : E.P (Iic (s+b*k)) w = w := conversion_power_cut hA k hv
    simpa only [h₁] using outer_projection_of_subset E measurableSet_Iic measurableSet_Iic hSub w
  have hEq := outer_projection_compl E (measurableSet_Iic (a := s+b*N)) w
  rw [hW, compl_Iic, add_eq_left] at hEq
  exact hEq

private theorem conversion_cut_complement (E : Spectrum H) (s : ℝ) (v : H.E) :
    v - E.P (Iic s) v = E.P (Ioi s) v := by
  have h := outer_projection_compl E (measurableSet_Iic (a := s)) v
  rw [compl_Iic] at h
  exact (sub_eq_iff_eq_add).2 (by simpa only [add_comm] using h.symm)

/-- A later unitary pays the next outside cutoff on the once-projected
column, while the preceding residual is bounded by unitarity. -/
private theorem conversion_cut_comp {E : Spectrum H} (U W : Unitary H H) {s t ε η : ℝ}
    (_hη : 0 ≤ η) {v : H.E}
    (hU : ‖E.P (Ioi s) (U v)‖ ≤ ε * ‖v‖)
    (hW : let w := E.P (Iic s) (U v); ‖E.P (Ioi t) (W w)‖ ≤ η * ‖w‖) :
    ‖E.P (Ioi t) (W (U v))‖ ≤ (ε+η) * ‖v‖ := by
  let w := E.P (Iic s) (U v)
  let z := U v - w
  let R := E.P (Ioi t)
  have hDec : U v = z+w := by dsimp [z]; abel
  have hWv : ‖w‖ ≤ ‖v‖ := by
    have h : ‖w‖ ≤ ‖U v‖ := (fromSpectral E).contract (measurableSet_Iic (a := s)) (U v)
    rwa [U.norm_map] at h
  calc
    ‖R (W (U v))‖ = ‖R (W z) + R (W w)‖ := by rw [hDec, map_add, map_add]
    _ ≤ ‖R (W z)‖ + ‖R (W w)‖ := norm_add_le _ _
    _ ≤ ‖z‖ + η * ‖w‖ := by
      apply add_le_add _ hW
      have h : ‖R (W z)‖ ≤ ‖W z‖ := (fromSpectral E).contract (measurableSet_Ioi (a := t)) (W z)
      rwa [W.norm_map] at h
    _ ≤ (ε+η) * ‖v‖ := by
      rw [add_mul]
      exact add_le_add (by simpa only [z, w, conversion_cut_complement] using hU)
        (mul_le_mul_of_nonneg_left hWv _hη)

private theorem conversion_cut_enlarge (E : Spectrum H) {s t : ℝ} (h : s ≤ t) (v : H.E) :
    ‖E.P (Ioi t) v‖ ≤ ‖E.P (Ioi s) v‖ := by
  have h' : E.P (Ioi t) (E.P (Ioi s) v) = E.P (Ioi t) v := by
    change (E.P (Ioi t) * E.P (Ioi s)) v = E.P (Ioi t) v
    rw [← E.inter _ _ measurableSet_Ioi measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi h)]
  have hNorm : ‖E.P (Ioi t) (E.P (Ioi s) v)‖ ≤ ‖E.P (Ioi s) v‖ :=
    (fromSpectral E).contract (measurableSet_Ioi (a := t)) (E.P (Ioi s) v)
  rwa [h'] at hNorm

end QG.Scalar.Dynamics.Radiation
