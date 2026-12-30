import QG.Scalar.Scattering.DatedPackets.DatedColourStep

/-! Finite graph chains of a dated colour preserve controlled energy and occupation reach. -/

noncomputable section

open Filter

namespace QG.Scalar.Scattering

open ScalarModel Boson

/-- A fixed number of generator applications pays the small norm factor at
each step, with at most that many adjacent positive-occupation moves. -/
theorem DatedColourStep.iterate {c : Constants} {x : Realized c} {S : Sectors x.H}
    {G : Spectrum x.H} (h : DatedColourStep x S G) (m k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v, v ∈ orderedLow S m → boundedEnergy x (c.hbar * (1/L)) v →
      let y := fun j => (datedColourApply G)^[j] v
      (∀ j < k, Graph G.operator (y j) (y (j+1))) ∧
      y k ∈ orderedLow S (m+k) ∧ boundedEnergy x (c.hbar * L ^ (-1+ε)) (y k) ∧
      ‖y k‖ ≤ (L ^ (-1+ε))^k * ‖v‖ ∧
      ∀ a, orderedCount S a (y k) ≠ 0 →
        ∃ b, orderedCount S b v ≠ 0 ∧ (0 < b → 0 < a) ∧
          a ≤ b+k ∧ b ≤ a+k ∧ (a+k)%2 = b%2 := by
  induction k generalizing ε with
  | zero =>
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL v hv hvE
    have hRadius : 1/L ≤ L ^ (-1+ε) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL (le_add_of_nonneg_right hε.le)
    simp only [Function.iterate_zero_apply, Nat.add_zero, pow_zero, one_mul]
    refine ⟨fun j hj => (Nat.not_lt_zero j hj).elim, hv,
      boundedEnergy_mono (mul_le_mul_of_nonneg_left hRadius c.quantum.le) hvE, le_rfl, ?_⟩
    exact fun a ha => ⟨a, ha, id, le_rfl, le_rfl, rfl⟩
  | succ k ih =>
    let η := min (ε/2) (1/2)
    have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
    have hηHalf : η ≤ 1/2 := min_le_right _ _
    have hηε : η ≤ ε/2 := min_le_left _ _
    have hScale : 0 < 1-η := by linarith
    have hExponent : (1-η)*(-1+η) ≤ -1+ε := by nlinarith [sq_nonneg η]
    filter_upwards [ih hη, (tendsto_rpow_atTop hScale).eventually (h (m+k) η hη),
      eventually_ge_atTop (1 : ℝ)] with L hPrevious hNext hL v hv hvE
    let y (j : ℕ) := (datedColourApply G)^[j] v
    have hy : y (k+1) = datedColourApply G (y k) :=
      Function.iterate_succ_apply' (datedColourApply G) k v
    obtain ⟨hGraph, hLow, hEnergy, hNorm, hReach⟩ := hPrevious v hv hvE
    have hL₀ : 0 < L := zero_lt_one.trans_le hL
    have hEnergyInput : boundedEnergy x (c.hbar * (1 / L ^ (1-η))) (y k) := by
      rw [one_div, ← Real.rpow_neg hL₀.le, neg_sub, show η-1 = -1+η by ring]
      exact hEnergy
    obtain ⟨hStep, hLow', hEnergy', hNorm', hAdjacent⟩ := hNext (y k) hLow hEnergyInput
    have hRadius : (L ^ (1-η)) ^ (-1+η) ≤ L ^ (-1+ε) := by
      rw [← Real.rpow_mul hL₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hL hExponent
    have hPrevRadius : L ^ (-1+η) ≤ L ^ (-1+ε) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    change (∀ j < k+1, Graph G.operator (y j) (y (j+1))) ∧
      y (k+1) ∈ orderedLow S (m+(k+1)) ∧ boundedEnergy x (c.hbar * L ^ (-1+ε)) (y (k+1)) ∧
      ‖y (k+1)‖ ≤ (L ^ (-1+ε))^(k+1) * ‖v‖ ∧
      ∀ a, orderedCount S a (y (k+1)) ≠ 0 →
        ∃ b, orderedCount S b v ≠ 0 ∧ (0 < b → 0 < a) ∧
          a ≤ b+(k+1) ∧ b ≤ a+(k+1) ∧ (a+(k+1))%2 = b%2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j < k
      · exact hGraph j hjk
      · have he : j = k := by omega
        subst j
        rwa [hy]
    · rw [hy, ← Nat.add_assoc]
      exact hLow'
    · rw [hy]
      exact boundedEnergy_mono (mul_le_mul_of_nonneg_left hRadius c.quantum.le) hEnergy'
    · calc
        ‖y (k+1)‖ ≤ (L ^ (1-η)) ^ (-1+η) * ‖y k‖ := by rw [hy]; exact hNorm'
        _ ≤ L ^ (-1+ε) * ((L ^ (-1+ε))^k * ‖v‖) := by
          apply mul_le_mul hRadius _ (norm_nonneg _) (by positivity)
          exact hNorm.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hPrevRadius k) (norm_nonneg _))
        _ = _ := by rw [pow_succ', mul_assoc]
    · intro a ha
      rw [hy] at ha
      obtain ⟨d, hd, l, hAdj⟩ := hAdjacent a ha
      obtain ⟨b, hb, _, hUpper, hLower, hParity⟩ := hReach d hd
      refine ⟨b, hb, ?_⟩
      rcases hAdj with ⟨ha', hd'⟩ | ⟨ha', hd'⟩ <;>
        exact ⟨by omega, by omega, by omega, by omega⟩

end QG.Scalar.Scattering
