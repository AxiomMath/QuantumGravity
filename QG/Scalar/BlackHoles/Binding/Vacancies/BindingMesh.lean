import QG.Scalar.BlackHoles.Binding.Vacancies.AssignedStripCover
import Mathlib.Order.Interval.Set.Union

/-! The logarithmic subdivision of each assigned-price strip in Volume V,
`sp:V:bins`. Its width controls the kinetic-to-table graph comparison. -/

noncomputable section
open Set QG.Canonical.BindingRanges

namespace QG.Scalar.Binding.BindingMesh

def length (i : ℕ) : ℝ := Real.exp ((i : ℝ) + 1) - Real.exp i

def count (i : ℕ) : ℕ := ⌈length i⌉₊

def step (i : ℕ) : ℝ := length i / count i

def endpoint (i k : ℕ) : ℝ := Real.exp i + k * step i

/-- Logarithms of half-open equal pieces in exponential coordinates. -/
def bin (i : ℕ) (k : Fin (count i)) : Set ℝ :=
  Ico (Real.log (endpoint i k)) (Real.log (endpoint i (k + 1 : ℕ)))

theorem length_pos (i : ℕ) : 0 < length i := by
  apply sub_pos.mpr
  exact Real.exp_lt_exp.mpr (by linarith)

theorem count_pos (i : ℕ) : 0 < count i := Nat.ceil_pos.mpr (length_pos i)

theorem step_pos (i : ℕ) : 0 < step i :=
  div_pos (length_pos i) (Nat.cast_pos.mpr (count_pos i))

theorem step_le_one (i : ℕ) : step i ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (count_pos i))).mpr (Nat.le_ceil _)

theorem endpoint_pos (i k : ℕ) : 0 < endpoint i k :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (Nat.cast_nonneg k) (step_pos i).le)

theorem endpoint_strictMono (i : ℕ) : StrictMono (endpoint i) := by
  intro k l h
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (step_pos i)) _

private theorem log_endpoint_strictMono (i : ℕ) : StrictMono (fun k => Real.log (endpoint i k)) :=
  fun k _l h => Real.log_lt_log (endpoint_pos i k) (endpoint_strictMono i h)

@[simp] theorem log_endpoint_zero (i : ℕ) : Real.log (endpoint i 0) = i := by
  simp [endpoint]

@[simp] theorem log_endpoint_count (i : ℕ) : Real.log (endpoint i (count i)) = (i : ℝ) + 1 := by
  have h : (count i : ℝ) * step i = length i := by
    rw [step, mul_div_cancel₀]
    exact (Nat.cast_pos.mpr (count_pos i) : (0 : ℝ) < count i).ne'
  rw [endpoint, h, length, add_sub_cancel, Real.log_exp]

/-- The original assigned strip is exactly the union of its logarithmic pieces. -/
theorem bin_cover (i : ℕ) : (⋃ k : Fin (count i), bin i k) = stripWindow i := by
  ext e
  constructor
  · intro he
    obtain ⟨k, hk⟩ := mem_iUnion.mp he
    have hlo := (log_endpoint_strictMono i).monotone (Nat.zero_le k.val)
    have hhi := (log_endpoint_strictMono i).monotone (Nat.succ_le_of_lt k.isLt)
    rw [log_endpoint_zero] at hlo
    rw [log_endpoint_count] at hhi
    exact ⟨hlo.trans hk.1, hk.2.trans_le hhi⟩
  · intro he
    have hb := Ico_subset_biUnion_Ico (count i) (fun k => Real.log (endpoint i k))
    rw [log_endpoint_zero, log_endpoint_count] at hb
    have he' := hb he
    obtain ⟨k, hk⟩ := mem_iUnion.mp he'
    obtain ⟨hkn, hk⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨⟨k, Finset.mem_range.mp hkn⟩, hk⟩

theorem bin_disjoint (i : ℕ) : Pairwise (fun k l : Fin (count i) => Disjoint (bin i k) (bin i l)) := by
  intro k l hkl
  have ordered {a b : Fin (count i)} (h : a < b) : Disjoint (bin i a) (bin i b) := by
    apply disjoint_left.mpr
    intro e he he'
    exact (not_le_of_gt he.2) (((log_endpoint_strictMono i).monotone (Nat.succ_le_of_lt h)).trans he'.1)
  rcases lt_or_gt_of_ne hkl with h | h
  · exact ordered h
  · exact (ordered h).symm

/-- Every bin has width at most the reciprocal of the strip's left exponential. -/
theorem width_le (i : ℕ) (k : Fin (count i)) :
    Real.log (endpoint i (k + 1 : ℕ)) - Real.log (endpoint i k) ≤ Real.exp (-(i : ℝ)) := by
  let a := endpoint i k
  let b := endpoint i (k + 1 : ℕ)
  have ha : 0 < a := endpoint_pos i k
  have hb : 0 < b := endpoint_pos i _
  have hba : b - a = step i := by simp [a, b, endpoint, Nat.cast_add]; ring
  have hla : Real.exp i ≤ a := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (step_pos i).le)
  rw [← Real.log_div hb.ne' ha.ne', Real.exp_neg]
  calc
    _ ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    _ = step i / a := by rw [← hba]; field_simp
    _ ≤ 1 / Real.exp i := div_le_div₀ zero_le_one (step_le_one i) (Real.exp_pos _) hla
    _ = _ := one_div _

end QG.Scalar.Binding.BindingMesh
