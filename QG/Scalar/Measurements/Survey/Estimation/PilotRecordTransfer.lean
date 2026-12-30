import QG.Scalar.Measurements.Survey.Estimation.PilotCyclicLaw

/-! Unhalved record distance on the original adaptive pilot tree. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotTree (histories childEquiv)
open private histories_zero histories_six history_mem from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree
open private pilot_child_weight pilot_child_sum pilot_prod_filter_succ
  from QG.Scalar.Measurements.Survey.Estimation.PilotCyclicLaw

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C}

/-- The sum of the absolute differences of the original record entries. -/
def pilotRecordDistance (T : PilotPlan w P N L C) (u v : Record → ℝ) : ℝ :=
  ∑ r ∈ T.records, |u r - v r|

/-- The actual next-prefix entries compared with the ideal one-step
transition applied to the actual parent mass. -/
def pilotBranchDefect (W : PilotCyclicKernel T) (mass : ℕ → Record → ℝ)
    (i : Fin 6) (r : ↥(histories T i.val)) : ℝ :=
  ∑ m : Fin (PilotAdmission.resultCount T i r.val),
    |mass (i.val + 1) ((childEquiv T i) ⟨r,m⟩).val -
      mass i.val r.val * W.weight i r.val m.val|

private theorem pilot_native_residue_lt (W : PilotCyclicKernel T) (i : Fin 6)
    (r : ↥(histories T i.val)) (m : Fin (PilotAdmission.resultCount T i r.val)) :
    m.val < (T.arms i r.val).P := by
  simpa only [PilotAdmission.resultCount, ite_eq_left (W.enabled i r.val)] using m.isLt

private theorem pilot_native_weight_sum (W : PilotCyclicKernel T) (i : Fin 6)
    (r : ↥(histories T i.val)) :
    ∑ m : Fin (PilotAdmission.resultCount T i r.val), W.weight i r.val m.val = 1 := by
  simpa only [mul_one] using (pilot_child_sum W i r (fun _ => 1)).trans
    (by simpa only [mul_one] using W.normalized i r)

private theorem pilot_prefix_distance_step (W : PilotCyclicKernel T) (mass : ℕ → Record → ℝ)
    (i : Fin 6) :
    (∑ q : ↥(histories T (i.val+1)), |mass (i.val+1) q.val - pilotPrefixWeight W (i.val+1) q.val|) ≤
      (∑ r : ↥(histories T i.val), |mass i.val r.val - pilotPrefixWeight W i.val r.val|) +
        ∑ r : ↥(histories T i.val), pilotBranchDefect W mass i r := by
  rw [← (childEquiv T i).sum_comp, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  let u := mass i.val r.val
  let v := pilotPrefixWeight W i.val r.val
  let q (m : Fin (PilotAdmission.resultCount T i r.val)) := W.weight i r.val m.val
  simp_rw [pilot_child_weight W i]
  calc
    _ ≤ ∑ m : Fin (PilotAdmission.resultCount T i r.val),
        (|u-v| * q m + |mass (i.val+1) ((childEquiv T i) ⟨r,m⟩).val - u * q m|) := by
      apply Finset.sum_le_sum
      intro m _
      have hm : 0 ≤ q m := W.nonneg i r m.val (pilot_native_residue_lt W i r m)
      have he : |u-v| * q m = |u*q m - v*q m| := by rw [← sub_mul, abs_mul, abs_of_nonneg hm]
      rw [he]
      exact (abs_sub_le _ (u * q m) _).trans_eq (add_comm _ _)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [q, pilot_native_weight_sum W, mul_one, u, v, pilotBranchDefect]

/-- Telescope the defects with the actual parent mass on every branch.
There is one sum over the six steps, with no cardinality multiplier. -/
theorem pilot_record_distance_le_defects (W : PilotCyclicKernel T) (mass : ℕ → Record → ℝ)
    (hRoot : mass 0 0 = 1) :
    pilotRecordDistance T (mass 6) (pilotCyclicWeight W) ≤
      ∑ i : Fin 6, ∑ r : ↥(histories T i.val), pilotBranchDefect W mass i r := by
  have h (n : ℕ) (hn : n ≤ 6) :
      (∑ r : ↥(histories T n), |mass n r.val - pilotPrefixWeight W n r.val|) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 6 => i.val < n),
          ∑ r : ↥(histories T i.val), pilotBranchDefect W mass i r := by
    induction n with
    | zero =>
      erw [Finset.sum_coe_sort (histories T 0)
        (fun r : Record => |mass 0 r - pilotPrefixWeight W 0 r|), histories_zero]
      simp [hRoot, pilotPrefixWeight]
    | succ n ih =>
      let i : Fin 6 := ⟨n, by omega⟩
      refine (pilot_prefix_distance_step W mass i).trans ?_
      have hi : i ∉ Finset.univ.filter (fun j : Fin 6 => j.val < n) := by simp [i]
      change _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val < i.val + 1),
        ∑ r : ↥(histories T j.val), pilotBranchDefect W mass j r
      rw [pilot_prod_filter_succ, Finset.sum_insert hi]
      exact (add_le_add (ih (by omega)) le_rfl).trans_eq (add_comm _ _)
  have hFinal := h 6 le_rfl
  erw [Finset.sum_coe_sort (histories T 6)
    (fun r : Record => |mass 6 r - pilotPrefixWeight W 6 r|), histories_six] at hFinal
  simpa only [pilotRecordDistance, pilotCyclicWeight,
    Finset.filter_true_of_mem (fun (i : Fin 6) _ => i.isLt)] using hFinal

/-- A discarded parent contributes at most twice its actual mass because
both the actual entries and the ideal one-step entries have that mass. -/
theorem pilot_branch_defect_le_twice_mass (W : PilotCyclicKernel T) (mass : ℕ → Record → ℝ)
    (i : Fin 6) (r : ↥(histories T i.val)) (hr : 0 ≤ mass i.val r.val)
    (hChild : ∀ m : Fin (PilotAdmission.resultCount T i r.val),
      0 ≤ mass (i.val+1) ((childEquiv T i) ⟨r,m⟩).val)
    (hSum : (∑ m : Fin (PilotAdmission.resultCount T i r.val),
      mass (i.val+1) ((childEquiv T i) ⟨r,m⟩).val) = mass i.val r.val) :
    pilotBranchDefect W mass i r ≤ 2 * mass i.val r.val := by
  unfold pilotBranchDefect
  calc
    _ ≤ ∑ m : Fin (PilotAdmission.resultCount T i r.val),
        (mass (i.val+1) ((childEquiv T i) ⟨r,m⟩).val + mass i.val r.val * W.weight i r.val m.val) := by
      apply Finset.sum_le_sum
      intro m _
      have hm := mul_nonneg hr (W.nonneg i r m.val (pilot_native_residue_lt W i r m))
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hChild m), abs_of_nonneg hm])
    _ = _ := by rw [Finset.sum_add_distrib, hSum, ← Finset.mul_sum, pilot_native_weight_sum W,
      mul_one, two_mul]

end QG.Scalar.Measurements.Stations
