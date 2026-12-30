import QG.Scalar.Measurements.Stations.Cells.StationCellWave

/-! Extract two powers of the width for each degree in the angular parameter. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace QG.Scalar.Measurements.Stations.StationCellWave

set_option autoImplicit false

/-- Move the width factors into the potential coefficients and set the
explicit source width to one. -/
def normalized (W : StationCellWave) : StationCellWave :=
  { W with
    width := 1
    potential := fun j s x => W.width ^ (if s then j else j + 2) * W.potential j s x }

private theorem product_normalized (w u v : ℝ) (g : ℕ → ℝ) (d k : ℕ) :
    w ^ (d + 2) * stationCellProduct u v (fun l => w ^ (2 * l) * g l) k =
      w ^ (2 * k) * stationCellProduct (w ^ (d + 2) * u) (w ^ d * v) g k := by
  cases k with
  | zero => simp [stationCellProduct, mul_assoc]
  | succ k =>
    have hPower : w ^ (d + 2) * w ^ (2 * k) = w ^ (2 * (k + 1)) * w ^ d := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hShift : w ^ (d + 2) * (v * (w ^ (2 * k) * g k)) =
        w ^ (2 * (k + 1)) * (w ^ d * v * g k) := by
      calc
        _ = (w ^ (d + 2) * w ^ (2 * k)) * (v * g k) := by ring
        _ = _ := by
          rw [hPower]
          ring
    simp only [stationCellProduct, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, mul_add, hShift]
    ring

/-- The coefficient of angular degree `k` has an exact factor of width to
the power `2 * k`, including at zero width. -/
theorem jet_normalized (W : StationCellWave) (f : ℝ → ℝ) (j k : ℕ) :
    W.jet f j k = fun x => W.width ^ (2 * k) * W.normalized.jet f j k x := by
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
    cases j with
    | zero =>
      by_cases hk : k = 0
      · subst k
        simp [jet_zero]
      · simp [jet_zero, hk, Pi.zero_def]
    | succ j =>
      have hLoad : W.load f j k = fun x => W.width ^ (2 * k) * W.normalized.load f j k x := by
        funext x
        have hFalse (l : ℕ) :
            W.normalized.potential l false x = W.width ^ (l + 2) * W.potential l false x := rfl
        have hTrue (l : ℕ) :
            W.normalized.potential l true x = W.width ^ l * W.potential l true x := rfl
        simp only [load, source, show W.normalized.jac = W.jac from rfl,
          show W.normalized.width = 1 from rfl, one_pow, mul_one, hFalse, hTrue]
        rw [mul_left_comm (W.width ^ (2 * k)) (W.jac x)]
        apply congrArg (fun t : ℝ => W.jac x * t)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hi : i.val ≤ j := Nat.le_of_lt_succ i.isLt
        have hExp : j + 2 - i.val = (j - i.val) + 2 := by omega
        have hJet : (fun l => W.jet f i.val l x) =
            fun l => W.width ^ (2 * l) * W.normalized.jet f i.val l x :=
          funext fun l => congrFun (ih i.val i.isLt l) x
        rw [hJet, hExp, mul_assoc (j.choose i.val : ℝ), product_normalized]
        ring
      have hJet := ih j (Nat.lt_succ_self j) k
      funext x
      rw [W.jet_succ f j k, W.normalized.jet_succ f j k, hJet, hLoad]
      simp only [deriv_const_mul_field, intervalIntegral.integral_const_mul,
        show W.normalized.rate = W.rate from rfl]
      ring


end QG.Scalar.Measurements.Stations.StationCellWave
