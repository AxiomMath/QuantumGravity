import QG.Scalar.Scattering.LowerClock.LowerClockBandDomain
import Mathlib.Analysis.PSeries

/-! An angular summation criterion on the exact finite-test occupation domain. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c}

open private hasSum_interleave from QG.Canonical.ActiveBands

/-- Both positive band families are summable if their actual lifted entries
have the inverse-square bound. The ordinary width-one band is included once. -/
theorem lowerClock_band_hasSum_of_entry_bound (p : Packets x) (A : CollisionData)
    (ϑ : LogMass.Cutoff) (d : ActiveBands.Data) (N : ℕ) (u v : x.H.E)
    (C : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a ∈ Finset.Icc 2 N, ∀ b ∈ Finset.Icc 2 N, ∀ n ∈ Finset.range (min a b-1),
      ∀ (k : ℕ) (o : Bool),
      let j := if o then 2*k+1 else (2*k+1)+1
      let K := ActiveBands.block d A c j (a-n) (b-n)
      ‖RadialForms.lifted x (RadialForms.active p ϑ (some (ActiveBands.width d j)) K) n u v‖ ≤
        C a b n / ((k : ℝ)+1)^2) :
    HasSum (fun j => LowerClock.band p A ϑ d j N u v)
      (∑' j, LowerClock.band p A ϑ d j N u v) := by
  let f j := LowerClock.band p A ϑ d j N u v
  have hrec : Summable (fun k : ℕ => 1 / ((k : ℝ)+1)^2) := by
    have hs := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs
  let Q := ∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a b-1), C a b n
  have H (o : Bool) : Summable (fun k => f (if o then 2*k+1 else (2*k+1)+1)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => Q / ((k : ℝ)+1)^2) ?_ ?_
    · simpa only [div_eq_mul_inv, one_mul] using hrec.mul_left Q
    · intro k
      unfold f LowerClock.band Q
      simp only [Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      exact h a ha b hb n hn k o
  exact (hasSum_interleave (f := f) (H true).hasSum (H false).hasSum).summable.hasSum

end QG.Scalar.Scattering
