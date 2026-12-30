import QG.Scalar.Scattering.LowerClock.LowerClockBandCore

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerClock_band_lift_zero_right from QG.Scalar.Scattering.LowerClock.LowerClockBandCore

/-- On two single-occupation waves, only their own occupation pair
contributes to the finite band, with all admissible shared spectators. -/
theorem late_band_arity {c : Constants} {x : Realized c} (p : Packets x)
    (A : CollisionData) (ϑ : Cutoff) (d : ActiveBands.Data) (j : ℕ) {r s N : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hrN : r ≤ N) (hsN : s ≤ N) (U V : x.H.E)
    (hU0 : ∀ m, r ≠ m → x.F.wave m U =ᵐ[volume] 0)
    (hV0 : ∀ m, s ≠ m → x.F.wave m V =ᵐ[volume] 0)
    (hUV : LowerClock.bandDomain p A ϑ d j N U V)
    (hVU : LowerClock.bandDomain p A ϑ d j N V U) :
    LowerClock.band p A ϑ d j N U V =
      ∑ n ∈ Finset.range (min r s - 1),
        RadialForms.lifted x
          (RadialForms.active p ϑ (some (ActiveBands.width d j))
            (ActiveBands.block d A c j (r-n) (s-n))) n U V := by
  let f (a b n : ℕ) := RadialForms.lifted x
    (RadialForms.active p ϑ (some (ActiveBands.width d j))
      (ActiveBands.block d A c j (a-n) (b-n))) n U V
  have hZero (a b n : ℕ) (ha : a ∈ Finset.Icc 2 N) (hb : b ∈ Finset.Icc 2 N)
      (hn : n ∈ Finset.range (min a b - 1)) (h : a ≠ r ∨ b ≠ s) : f a b n = 0 := by
    have hn' := Finset.mem_range.mp hn
    have hAn : 2 ≤ a - n := by omega
    have hBn : 2 ≤ b - n := by omega
    rcases h with h | h
    · have hWave : x.F.wave ((a-n)+n) U =ᵐ[volume] 0 := by
        rw [Nat.sub_add_cancel (show n ≤ a by omega)]
        exact hU0 a h.symm
      exact lowerClock_lifted_zero_left p hAn hBn ϑ
        (w := some (ActiveBands.width d j)) (ActiveBands.width_bounds d j)
        (ActiveBands.block d A c j (a-n) (b-n)) n U V hWave (hUV a ha b hb n hn)
    · have hWave : x.F.wave ((b-n)+n) V =ᵐ[volume] 0 := by
        rw [Nat.sub_add_cancel (show n ≤ b by omega)]
        exact hV0 b h.symm
      exact lowerClock_band_lift_zero_right p A ϑ d j hAn hBn n U V hWave
        (hVU b hb a ha n (by rwa [min_comm]))
  have hR : r ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hr, hrN⟩
  have hS : s ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hs, hsN⟩
  change (∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N,
    ∑ n ∈ Finset.range (min a b - 1), f a b n) =
    ∑ n ∈ Finset.range (min r s - 1), f r s n
  calc
    _ = ∑ b ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min r b - 1), f r b n := by
      rw [Finset.sum_eq_single_of_mem r hR]
      exact fun a ha h => Finset.sum_eq_zero fun b hb =>
        Finset.sum_eq_zero fun n hn => hZero a b n ha hb hn (.inl h)
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem s hS]
      exact fun b hb h => Finset.sum_eq_zero fun n hn => hZero r b n hR hb hn (.inr h)

end QG.Scalar.Scattering
