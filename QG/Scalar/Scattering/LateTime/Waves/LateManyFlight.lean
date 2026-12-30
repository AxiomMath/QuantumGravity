import QG.Scalar.Scattering.LateTime.Waves.LateManyClamp
import QG.Scalar.Scattering.LateTime.Waves.LateManySector
import QG.Scalar.Scattering.LateTime.Waves.LateSplitFlight

/-! Uniform approximation of the entire excess flight before any
lower letter. Energy is localized on a plateau before projection. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {S : Sectors x.H}
    {E : ℝ} {n N : ℕ}

private theorem late_many_count (hF : x.F = S.fock c.hbar) (hE : 0 < E)
    (m : ℕ) (hm : m ≤ N) :
    ∃ C ≥ (0 : ℝ), ∀ {n : ℕ} {a b δ η D : ℝ} {v : ℝ → x.H.E},
      2 ≤ n → 0 < a → δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ η →
      LateSplitFlight x S n N a b δ η (E/2) D v →
      ∀ t, 1 ≤ |t| * η^6 →
        ∃ u, ‖orderedCount S m (v t) - u‖ ≤ C*D*η ∧
          LateManyWave x N t E (C*D) (C*D/δ) u := by
  obtain ⟨K,hK,hi⟩ := late_many_input c m hE
  obtain ⟨B,hB,hb⟩ := late_many_sector hF m
  let C := B*(1+K)
  have hBC : B ≤ C := le_mul_of_one_le_right hB (le_add_of_nonneg_right hK)
  have hC := hB.trans hBC
  refine ⟨C,hC,?_⟩
  intro n a b δ η D v hn ha hδ hη hv t ht
  have hD := hv.flight.nonneg
  rcases le_or_gt m n with hmn | hnm
  · refine ⟨0,?_,LateManyWave.zero.mono le_rfl (by positivity) (by positivity [hδ.1])⟩
    rw [hv.vanish t m hmn,sub_zero,norm_zero]
    positivity
  have hcap : ∀ᵐ k ∂volume, E/2 < (freeTotal c.hbar k).1 → S.wave m (v t) k = 0 := by
    have hw := (boundedEnergy_iff _ _).mp (hv.energy t) m
    rw [show x.F.wave = S.wave by rw [hF]; rfl] at hw
    exact hw
  obtain ⟨f,hf,hf₀,hleg,e,he,he₂,heq⟩ := hi (hv.flight m) hn hnm ha hη t ht hcap
  obtain ⟨u,hu,hs⟩ := hb hδ hD (mul_nonneg hK hD) (mul_nonneg hD hη)
    f hf hf₀ hleg (v t) e he he₂ heq
  have heq' : B*(D+K*D) = C*D := by unfold C; ring
  rw [heq'] at hs
  refine ⟨u,hu.trans ?_,(hs.count hm (by positivity) (by positivity [hδ.1])).mono le_rfl
    (mul_le_mul_of_nonneg_right hBC hD) le_rfl⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hD) hη

/-- The power cost of the screen is a single inverse leg floor,
independent of the number of groups or the observation date. -/
theorem late_many_flight (hF : x.F = S.fock c.hbar) (N : ℕ) (hE : 0 < E) :
    ∃ C ≥ (0 : ℝ), ∀ {n : ℕ} {a b δ η D : ℝ} {v : ℝ → x.H.E},
      2 ≤ n → 0 < a → δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ η →
      LateSplitFlight x S n N a b δ η (E/2) D v →
      ∀ t, 1 ≤ |t| * η^6 →
        ∃ u, ‖v t - u‖ ≤ C*D*η ∧ LateManyWave x N t E (C*D) (C*D/δ) u := by
  choose C hC h using fun m : Fin (N+1) => late_many_count hF hE m.val (Nat.le_of_lt_succ m.isLt)
  refine ⟨∑ m, C m, Finset.sum_nonneg (fun m _ => hC m),?_⟩
  intro n a b δ η D v hn ha hδ hη hv t ht
  choose u hu hw using fun m => h m hn ha hδ hη hv t ht
  have hsum : (∑ m : Fin (N+1), orderedCount S m.val (v t)) = v t :=
    (Fin.sum_univ_eq_sum_range (fun i => orderedCount S i (v t)) _).trans
      (orderedLow_sum S (hv.low t))
  refine ⟨∑ m, u m,?_,?_⟩
  · calc
      _ = ‖∑ m : Fin (N+1), (orderedCount S m.val (v t) - u m)‖ := by
        rw [Finset.sum_sub_distrib,hsum]
      _ ≤ ∑ m, C m*D*η := (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hu m)
      _ = _ := by simp only [Finset.sum_mul]
  simpa only [Finset.sum_mul,Finset.sum_div] using LateManyWave.sum
    (A:=fun m => C m*D) (B:=fun m => C m*D/δ) Finset.univ (fun m _ => hw m)

end QG.Scalar.Scattering
