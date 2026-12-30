import QG.Scalar.Scattering.LateTime.Waves.LateManyClamp
import QG.Scalar.Scattering.LateTime.Waves.LateFlightTime
import QG.Scalar.Scattering.LateTime.Waves.LateManySum

/-! The supremum bound pays for a norm error in a regularized
operator. The energy support removes the input gate at a single count. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical Boson

variable {c : Constants} {x : Realized c} {n N : ℕ} {t E D L : ℝ}

theorem LateManyProfile.continuous {f : Sector n} (hf : LateManyProfile c E D L f)
    (hL : 0 ≤ L) (i : Spins n) : Continuous (fun k => f k i) := by
  have hl : LipschitzWith ⟨L,hL⟩ (fun k => f k i) := by
    apply LipschitzWith.of_dist_le_mul
    intro k k'
    rw [dist_eq_norm,dist_eq_norm]
    exact hf.lip k k' i
  exact hl.continuous

private theorem late_many_support {f : SignedPhasePartition n → Sector n}
    (hf : ∀ p, LateManyProfile c E D L (f p)) (k : Shell n)
    (h : signedPhaseSector c t f k ≠ 0) :
    ‖k‖ ≤ 1 ∧ (freeTotal c.hbar k).1 ≤ E := by
  by_contra he
  apply h
  funext i
  exact Finset.sum_eq_zero (fun p _ => mul_eq_zero_of_right _ (not_ne_iff.mp
    (fun hp => he ((hf p).support k i hp))))

theorem late_many_norm (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {c : Constants} {x : Realized c} {t E D L : ℝ} {u : x.H.E},
      0 ≤ D → 0 ≤ L → LateManyWave x N t E D L u → ‖u‖ ≤ C*D := by
  choose A hA ha using late_flight_box_norm
  let M (n : ℕ) := (Fintype.card (SignedPhasePartition n) : ℝ)
  let I := Finset.range (N+1)
  let B := ∑ n ∈ I, (A n * M n)^2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,?_⟩
  intro c x t E D L u hD hL hu
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hB,← (fock_sector_diagonal_hasSum x.F _).tsum_eq,
    tsum_eq_sum (s := I)]
  · unfold B
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨f,hf,_,he⟩ := hu.2 n (by simpa [I] using hn)
    let w := signedPhaseSector c t f
    have hbox : LateTreeBox w 0 (M n*D) := by
      constructor
      · intro k i
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _p : SignedPhasePartition n, D := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [norm_mul,signedPhaseFactor_norm,one_mul]
            exact (hf p).size k i
          _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      intro k i hk j
      have hw : w k ≠ 0 := fun hz => hk (by rw [hz]; rfl)
      exact ⟨norm_nonneg _, (norm_le_pi_norm _ _).trans (late_many_support hf k hw).1⟩
    have hm : 0 ≤ M n := Nat.cast_nonneg _
    have hn' := ha n (mul_nonneg hm hD) hbox (late_many_l2 t hL hf)
    rw [sectorInner_congr he he,← mul_pow, mul_assoc]
    exact (Real.sqrt_le_iff.mp hn').2
  intro n hn
  have hz := (finiteCount_iff N _).mp hu.1 n (by simpa [I] using hn)
  rw [sectorInner_congr hz hz]
  simp [sectorInner]

theorem LateManyWave.cut {u : x.H.E} (h : LateManyWave x N t E D L u) {B : ℝ} {J : ℕ}
    (hE : E < B) (hcap : E ≤ c.mass * Real.exp (-((n : ℝ)^2)))
    (hn : 2 ≤ n) (hj : n ≤ J) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    LateManyRow c t E D L (x.F.wave n (LowerClock.cut x B J u)) := by
  obtain ⟨f,hf,hp,he⟩ := (h.count (le_max_left N n) hD hL).2 n (le_max_right _ _)
  refine ⟨f,hf,hp,?_⟩
  filter_upwards [LowerClock.cut_wave x B J n u,he,ae_shell_leg_ne_zero n] with k hk heq hnz
  rw [hk,heq]
  by_cases hz : signedPhaseSector c t f k = 0
  · simp [hz]
  have hfree := (late_many_support hf k hz).2
  let i : Fin n := ⟨0,by omega⟩
  have hpos : 0 < (freeTotal c.hbar k).1 := by
    rw [freeTotal_time]
    exact lt_of_lt_of_le (mul_pos c.quantum (norm_pos_iff.mpr (hnz i)))
      (Finset.single_le_sum (f := fun j => c.hbar * ‖k j‖)
        (fun _ _ => mul_nonneg c.quantum.le (norm_nonneg _)) (Finset.mem_univ i))
  rw [LowerClock.energySlice_eq B n (by omega)]
  exact ite_eq_left ⟨Finset.mem_Icc.mpr ⟨hn,hj⟩,⟨hpos,hfree.trans_lt hE⟩,hfree.trans hcap⟩

end QG.Scalar.Scattering
