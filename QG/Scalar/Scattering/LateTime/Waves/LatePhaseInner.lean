import QG.Scalar.Scattering.LateTime.Waves.LatePhaseWave
import QG.Scalar.Scattering.LateTime.Waves.LatePhasePair
import QG.Scalar.Scattering.Collision.Generators.Core

/-! One comparison for all the occupations at both ends. The active
time T need be bounded by only one split date. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

theorem late_phase_inner (N M : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {c : Constants} {x : Realized c} {i j : Bool}
      {t s T η D L : ℝ} {u v : x.H.E},
      t ≤ 0 → 0 ≤ s → 0 < T → η ∈ Ioc (0 : ℝ) 1 → 1 ≤ T*η^6 →
      0 ≤ D → 0 ≤ L → L*(1/(T*η^5)) ≤ D*η →
      ((i = true ∧ T ≤ -t) ∨ (j = true ∧ T ≤ s)) →
      LatePhaseWave x N i t D L u → LatePhaseWave x M j s D L v →
        ‖⟪v,u⟫_ℂ‖ ≤ C*D^2*η := by
  choose A hA hpair using late_phase_pair
  let I := Finset.range (min N M+1)
  refine ⟨∑ n ∈ I, A n, Finset.sum_nonneg (fun n _ => hA n), ?_⟩
  intro c x i j t s T η D L u v ht hs hT hη hscale hD hL hmod hsplit hu hv
  have hinner : ⟪v,u⟫_ℂ = ∑ n ∈ I, sectorInner (x.F.wave n v) (x.F.wave n u) := by
    refine (x.F.inner v u).unique (hasSum_sum_of_ne_finset_zero fun n hn => ?_)
    have hlt : N < n ∨ M < n := by
      simp only [I,Finset.mem_range] at hn
      omega
    rcases hlt with h | h
    · rw [Boson.sectorInner_congr EventuallyEq.rfl ((finiteCount_iff N u).mp hu.1 n h)]
      simp [sectorInner]
    · rw [Boson.sectorInner_congr ((finiteCount_iff M v).mp hv.1 n h) EventuallyEq.rfl]
      simp [sectorInner]
  rw [hinner,Finset.sum_mul,Finset.sum_mul]
  refine norm_sum_le_of_le I fun n hn => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  exact hpair n ht hs hT hη hscale hD hL hmod hsplit (hu.2 n (le_min_iff.mp h).1)
    (hv.2 n (le_min_iff.mp h).2)

end QG.Scalar.Scattering
