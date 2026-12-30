import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadControl
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadTailExpand
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadUniform

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}

/-- Approximation by joint columns is equivalent to subpower Hilbert norm
and rapid tails beyond every positive-power spectral cutoff. -/
theorem BroadApproxColumn.iff (hE : E.nonnegative) (hL : Tendsto L atTop atTop)
    {v : ℕ → H.E} :
    BroadApproxColumn E L v ↔
      ((∀ ξ > (0 : ℝ), ∀ᶠ n in atTop, ‖v n‖ ≤ L n ^ ξ) ∧
        ∀ ξ > (0 : ℝ), ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
          ‖E.P (Ioi (L n ^ ξ)) (v n)‖ ≤ L n ^ (-p)) := by
  constructor
  · intro hv
    constructor
    · intro ξ hξ
      obtain ⟨u, hu, hApprox⟩ := hv 1 zero_lt_one
      obtain ⟨M, hM, hGraph⟩ := hu.price hL 0
      filter_upwards [hApprox, hGraph, hM (ξ / 2) (half_pos hξ),
        hL.eventually_ge_atTop (1 : ℝ),
        ((tendsto_rpow_atTop (half_pos hξ)).comp hL).eventually_ge_atTop (2 : ℝ)]
        with n hError hGraphAt hPrice hLn hLarge
      obtain ⟨_, z, hz, hzNorm⟩ := hGraphAt
      have huEq : u n = z := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hz)
      have huNorm : ‖u n‖ ≤ L n ^ (ξ / 2) := by
        rw [huEq]
        exact hzNorm.trans ((le_abs_self _).trans (by simpa only [zero_add] using hPrice))
      have hError' : ‖v n - u n‖ ≤ L n ^ (ξ / 2) :=
        hError.trans (Real.rpow_le_rpow_of_exponent_le hLn (by linarith))
      calc
        ‖v n‖ ≤ ‖u n‖ + ‖v n - u n‖ := norm_le_norm_add_norm_sub' _ _
        _ ≤ L n ^ (ξ / 2) + L n ^ (ξ / 2) := add_le_add huNorm hError'
        _ = 2 * L n ^ (ξ / 2) := by ring
        _ ≤ L n ^ (ξ / 2) * L n ^ (ξ / 2) :=
          mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg (zero_le_one.trans hLn) _)
        _ = L n ^ ξ := by rw [← Real.rpow_add (zero_lt_one.trans_le hLn), add_halves]
    · intro ξ hξ p hp
      have hp' : 0 < p + 1 := by positivity
      obtain ⟨u, hu, hApprox⟩ := hv (p + 1) hp'
      filter_upwards [hApprox, broad_tail_column hE hL hu ξ (p + 1) hξ hp',
        hL.eventually_ge_atTop (2 : ℝ)] with n hError hTail hLn
      let P := E.P (Ioi (L n ^ ξ))
      have hLn₀ : 0 < L n := (by norm_num : (0 : ℝ) < 2).trans_le hLn
      have hProjection : ‖P (v n - u n)‖ ≤ ‖v n - u n‖ :=
        (fromSpectral E).contract measurableSet_Ioi _
      calc
        ‖P (v n)‖ ≤ ‖P (u n)‖ + ‖P (v n - u n)‖ := by
          rw [map_sub]
          exact norm_le_norm_add_norm_sub' _ _
        _ ≤ L n ^ (-(p + 1)) + L n ^ (-(p + 1)) := add_le_add hTail (hProjection.trans hError)
        _ = 2 * L n ^ (-(p + 1)) := by ring
        _ ≤ L n * L n ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_right hLn (Real.rpow_nonneg hLn₀.le _)
        _ = L n ^ (-p) := by
          rw [mul_comm (L n), ← Real.rpow_add_one hLn₀.ne', show -(p + 1) + 1 = -p by ring]
  · rintro ⟨hNorm, hTail⟩ p hp
    obtain ⟨u, hu, hApprox⟩ := broad_tail_expand hE hL hNorm hTail
    exact ⟨u, hu, hApprox p hp⟩

/-- A finite sum preserves column approximation when its cardinality is
subpower and every selection along a cofinal sequence has the approximation. -/
theorem BroadApproxColumn.sum (hE : E.nonnegative) (hL : Tendsto L atTop atTop)
    {I : ℕ → Finset ℕ} (hI : subpower atTop L (fun n => ((I n).card : ℝ)) 0)
    {v : ℕ → ℕ → H.E}
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ i : ℕ → ℕ, (∀ n, i n ∈ I (φ n)) →
      BroadApproxColumn E (L ∘ φ) (fun n => v (φ n) (i n))) :
    BroadApproxColumn E L (fun n => ∑ i ∈ I n, v n i) := by
  have hCard (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ((I n).card : ℝ) ≤ L n ^ η := by
    filter_upwards [hI η hη] with n hn
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (I n).card), zero_add] using hn
  apply (BroadApproxColumn.iff hE hL).2
  constructor
  · intro ξ hξ
    have hTerms : ∀ᶠ n in atTop, ∀ i ∈ I n, ‖v n i‖ ≤ L n ^ (ξ / 2) :=
      broad_uniform (fun n i => i ∈ I n) (fun n i => ‖v n i‖ ≤ L n ^ (ξ / 2))
        (fun φ hφ i hi => ((BroadApproxColumn.iff hE (hL.comp hφ)).1 (h φ hφ i hi)).1
          (ξ / 2) (half_pos hξ))
    filter_upwards [hTerms, hCard (ξ / 2) (half_pos hξ), hL.eventually_gt_atTop (0 : ℝ)]
      with n hBound hCardAt hLn
    calc
      ‖∑ i ∈ I n, v n i‖ ≤ ∑ _i ∈ I n, L n ^ (ξ / 2) := norm_sum_le_of_le _ hBound
      _ = ((I n).card : ℝ) * L n ^ (ξ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L n ^ (ξ / 2) * L n ^ (ξ / 2) :=
        mul_le_mul_of_nonneg_right hCardAt (Real.rpow_nonneg hLn.le _)
      _ = L n ^ ξ := by rw [← Real.rpow_add hLn, add_halves]
  · intro ξ hξ p hp
    have hp' : 0 < p + 1 := by positivity
    have hTerms : ∀ᶠ n in atTop, ∀ i ∈ I n, ‖E.P (Ioi (L n ^ ξ)) (v n i)‖ ≤ L n ^ (-(p + 1)) :=
      broad_uniform (fun n i => i ∈ I n)
        (fun n i => ‖E.P (Ioi (L n ^ ξ)) (v n i)‖ ≤ L n ^ (-(p + 1)))
        (fun φ hφ i hi => ((BroadApproxColumn.iff hE (hL.comp hφ)).1 (h φ hφ i hi)).2
          ξ hξ (p + 1) hp')
    filter_upwards [hTerms, hCard 1 zero_lt_one, hL.eventually_gt_atTop (0 : ℝ)]
      with n hBound hCardAt hLn
    rw [map_sum]
    calc
      _ ≤ ∑ _i ∈ I n, L n ^ (-(p + 1)) := norm_sum_le_of_le _ hBound
      _ = ((I n).card : ℝ) * L n ^ (-(p + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L n ^ (1 : ℝ) * L n ^ (-(p + 1)) :=
        mul_le_mul_of_nonneg_right hCardAt (Real.rpow_nonneg hLn.le _)
      _ = L n ^ (-p) := by rw [← Real.rpow_add hLn, show 1 + -(p + 1) = -p by ring]

end QG.Scalar.Dynamics.Radiation
