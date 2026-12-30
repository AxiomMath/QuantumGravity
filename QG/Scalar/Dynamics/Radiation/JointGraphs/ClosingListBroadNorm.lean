import QG.ScalarModel.WordArray
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Norm estimates for a projected sandwich and the removal of its output projection. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel

set_option autoImplicit false

/-- An identity on the projected test column gives a bound on the full masked incident column. -/
theorem broad_projected_norm {H : Hilbert} (X M T : Op H)
    (hX : ∀ v, ‖X v‖ ≤ ‖v‖) (hM : ∀ v, ‖M v‖ ≤ ‖v‖)
    (hXM : Commute X M) {K : ℝ} (hT : ‖T‖ ≤ K) (v p q u y : H.E)
    (h : X (T p) = X (u+q)) :
    ‖X ((M*T*M) v) - X y‖ ≤ K*‖M v-p‖ + ‖u‖ + ‖M q-y‖ := by
  change ‖X (M (T (M v))) - X y‖ ≤ _
  have hComm (w : H.E) : X (M w) = M (X w) := DFunLike.congr_fun hXM.eq w
  have hMiddle : X (M (T p)) = X (M (u+q)) := by rw [hComm, h, ← hComm]
  have hFirst : ‖X (M (T (M v))) - X (M (T p))‖ ≤ K*‖M v-p‖ := by
    rw [← map_sub, ← map_sub, ← map_sub]
    exact ((hX _).trans (hM _)).trans (T.le_of_opNorm_le hT _)
  have hSecond : ‖X (M (T p)) - X y‖ ≤ ‖u‖ + ‖M q-y‖ := calc
    _ ≤ ‖X (M (T p)) - X (M q)‖ + ‖X (M q) - X y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖X (M u)‖ + ‖X (M q-y)‖ := by
      simp only [hMiddle, map_add, add_sub_cancel_right, map_sub]
    _ ≤ _ := add_le_add ((hX _).trans (hM _)) (hX _)
  calc
    _ ≤ ‖X (M (T (M v))) - X (M (T p))‖ + ‖X (M (T p)) - X y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K*‖M v-p‖ + (‖u‖ + ‖M q-y‖) := add_le_add hFirst hSecond
    _ = _ := (add_assoc _ _ _).symm

/-- Approximation by fixed columns of the output projection bounds the restored error. -/
theorem broad_restore_norm {H : Hilbert} (X P T : Op H)
    (hX : ∀ v, ‖X v‖ ≤ ‖v‖) (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    {K : ℝ} (hT : ∀ v, ‖T v‖ ≤ K*‖v‖) (v y b z : H.E)
    (hb : X (T b) = T b) (hz : X z = z) :
    ‖(P*T*P) v - y‖ ≤ K*‖P v-v‖ + 2*K*‖v-b‖ + ‖X (T v)-X y‖ + 2*‖y-z‖ + ‖P y-y‖ := by
  change ‖P (T (P v)) - y‖ ≤ _
  have hIncident : ‖P (T (P v)) - P (T v)‖ ≤ K*‖P v-v‖ := by
    rw [← map_sub, ← map_sub]
    exact (hP _).trans (hT _)
  have hInput : ‖T v-X (T v)‖ ≤ 2*K*‖v-b‖ := calc
    _ = ‖T (v-b) - X (T (v-b))‖ := by congr 1; simp only [map_sub, hb]; abel
    _ ≤ ‖T (v-b)‖ + ‖X (T (v-b))‖ := norm_sub_le _ _
    _ ≤ K*‖v-b‖ + K*‖v-b‖ := add_le_add (hT _) ((hX _).trans (hT _))
    _ = _ := by ring
  have hOutput : ‖X y-y‖ ≤ 2*‖y-z‖ := calc
    _ = ‖X (y-z) - (y-z)‖ := by congr 1; simp only [map_sub, hz]; abel
    _ ≤ ‖X (y-z)‖ + ‖y-z‖ := norm_sub_le _ _
    _ ≤ ‖y-z‖ + ‖y-z‖ := add_le_add (hX _) le_rfl
    _ = _ := (two_mul _).symm
  have hProjected : ‖T v-y‖ ≤ 2*K*‖v-b‖ + (‖X (T v)-X y‖ + 2*‖y-z‖) := calc
    _ ≤ ‖T v-X (T v)‖ + ‖X (T v)-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖T v-X (T v)‖ + (‖X (T v)-X y‖ + ‖X y-y‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ _ := add_le_add hInput (add_le_add le_rfl hOutput)
  have hOuter : ‖P (T v)-y‖ ≤ ‖T v-y‖ + ‖P y-y‖ := calc
    _ ≤ ‖P (T v)-P y‖ + ‖P y-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (by rw [← map_sub]; exact hP _) le_rfl
  calc
    _ ≤ ‖P (T (P v)) - P (T v)‖ + ‖P (T v)-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K*‖P v-v‖ + (‖T v-y‖ + ‖P y-y‖) := add_le_add hIncident hOuter
    _ ≤ K*‖P v-v‖ + ((2*K*‖v-b‖ + (‖X (T v)-X y‖ + 2*‖y-z‖)) + ‖P y-y‖) :=
      add_le_add le_rfl (add_le_add hProjected le_rfl)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
