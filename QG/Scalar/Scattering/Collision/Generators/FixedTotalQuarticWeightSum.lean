import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetLimitDerivative
import QG.Scalar.Scattering.Collision.Occupation.PairEnergyCountBound
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Sum the exact diagonal Wick multiplicities between physical weights. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private norm_le_of_inner_bound from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetLimitDerivative
open private norm_fixedTotalWeightDecode_coord norm_fixedTotalWeightCut_coord_le
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

/-- The exact two-active-leg Wick price, including the external spin-pair
Schur factor, after decoding one weight and encoding the other. -/
def quarticWeightPrice (δ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-δ * n) * ((Fintype.card (Spins 2) : ℝ)^2 *
    ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ)/2))

theorem quarticWeightPrice_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ quarticWeightPrice δ n := by
  unfold quarticWeightPrice
  positivity

theorem quarticWickCard (n : ℕ) : Fintype.card (Fin 2 ↪ Fin (2+n)) = (2+n)*(1+n) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_succ, Nat.descFactorial_succ]
  simp [Nat.add_comm 2 n, Nat.add_comm 1 n]
  exact Nat.mul_comm _ _

theorem summable_quarticWeightPrice {δ : ℝ} (hδ : 0 < δ) :
    Summable (quarticWeightPrice δ) := by
  let S : ℝ := (Fintype.card (Spins 2) : ℝ)^2
  have hs : Summable (fun n : ℕ => (9*S) * ((n : ℝ)^2 * Real.exp (-δ*n) +
      (n : ℝ)^0 * Real.exp (-δ*n))) := by
    exact ((Real.summable_pow_mul_exp_neg_nat_mul 2 hδ).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hδ)).mul_left _
  refine hs.of_nonneg_of_le (quarticWeightPrice_nonneg δ) fun n => ?_
  have hbound : (((2+n)*(1+n) : ℕ) : ℝ) / 2 ≤ 9 * ((n : ℝ)^2 + 1) := by
    push_cast
    nlinarith only [sq_nonneg ((n : ℝ)-1), Nat.cast_nonneg (α := ℝ) n]
  rw [quarticWeightPrice, quarticWickCard n]
  calc
    _ ≤ Real.exp (-δ * n) * (S * (9 * ((n : ℝ)^2+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity)
    _ = _ := by rw [pow_zero]; ring

/-- A finite-cut family whose entries are the exact weighted spectator
terms has a norm limit with those same Wick prices. Only the gap controls
the absolute occupation series. -/
theorem exists_quarticWeightCount_limit {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (F : ℕ → Fibre → Fibre → ℂ) (T : ℕ → Fibre →L[ℂ] Fibre)
    (hT : ∀ N u v, ⟪v,T N u⟫_ℂ = ∑ n ∈ Finset.range (N+1), F n u v)
    (hF : ∀ n u v, ‖F n u v‖ ≤ C * quarticWeightPrice δ n * ‖u n‖ * ‖v n‖) :
    ∃ U : Fibre →L[ℂ] Fibre, Tendsto T atTop (𝓝 U) ∧
      (∀ N, ‖T N‖ ≤ C * ∑' n, quarticWeightPrice δ n) ∧
      ‖U‖ ≤ C * ∑' n, quarticWeightPrice δ n := by
  let w := quarticWeightPrice δ
  have hw := summable_quarticWeightPrice hδ
  have hw₀ : ∀ n, 0 ≤ w n := quarticWeightPrice_nonneg δ
  have hsum {s : Finset ℕ} (u v : Fibre) :
      ‖∑ n ∈ s, F n u v‖ ≤ (C * ∑ n ∈ s, w n) * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ∑ n ∈ s, ‖F n u v‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ s, C * w n * ‖u‖ * ‖v‖ := by
        apply Finset.sum_le_sum
        intro n _
        exact (hF n u v).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) u n)
            (mul_nonneg hC (hw₀ n)))
          (lp.norm_apply_le_norm (by norm_num) v n) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hC (hw₀ n)) (norm_nonneg _)))
      _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]
  have hB (N : ℕ) : ‖T N‖ ≤ C * ∑' n, w n := by
    apply norm_le_of_inner_bound _ (mul_nonneg hC (tsum_nonneg hw₀))
    intro u v
    rw [hT]
    exact (hsum u v).trans (by gcongr; exact hw.sum_le_tsum _ (fun n _ => hw₀ n))
  have hDiff {N L : ℕ} (hNL : N ≤ L) :
      ‖T L-T N‖ ≤ C * ((∑ n ∈ Finset.range (L+1), w n) - ∑ n ∈ Finset.range (N+1), w n) := by
    let s := Finset.range (N+1)
    let t := Finset.range (L+1)
    have hst : s ⊆ t := Finset.range_mono (Nat.succ_le_succ hNL)
    have hs : (∑ n ∈ t \ s, w n) = (∑ n ∈ t, w n) - ∑ n ∈ s, w n :=
      eq_sub_of_add_eq (Finset.sum_sdiff hst)
    rw [← hs]
    apply norm_le_of_inner_bound _ (mul_nonneg hC (Finset.sum_nonneg fun n _ => hw₀ n))
    intro u v
    rw [sub_apply, inner_sub_right, hT, hT,
      ← eq_sub_of_add_eq (Finset.sum_sdiff (f := fun n => F n u v) hst)]
    exact hsum u v
  have hP : Tendsto (fun N => C * ∑ n ∈ Finset.range (N+1), w n) atTop (𝓝 (C * ∑' n, w n)) :=
    (hw.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul C
  have hCauchy : CauchySeq T := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hP) (ε/2) (half_pos hε))
    refine ⟨N, fun L hL => ?_⟩
    rw [dist_eq_norm]
    refine (hDiff hL).trans_lt ?_
    rw [mul_sub]
    have hL' := hN L hL
    have hN' := hN N le_rfl
    rw [Real.dist_eq] at hL' hN'
    linarith only [(abs_lt.mp hL').2, (abs_lt.mp hN').1]
  obtain ⟨U,hU⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨U,hU,hB,le_of_tendsto hU.norm (Eventually.of_forall hB)⟩

/-- Using the transported unit-rest waves, the exact cutoff pairings of the
quartic have a norm limit across strictly separated physical number
weights. No further price is attached to spectator spin or count. -/
theorem exists_fixedTotalQuartic_weightedCount_limit
    (M : BlockLaw) {P : Four} (hP : P ∈ futureCone) {C α β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) (hgap : β < α)
    (hM : ∀ n (u v : FixedTotalOccupationSum P hP),
      ‖fixedTotalLifted M P 0 0 n (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v)‖ ≤
        (Fintype.card (Spins 2) : ℝ)^2 * ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ)/2) *
          C * ‖u (0+n)‖ * ‖v (0+n)‖)
    (T : ℕ → Fibre →L[ℂ] Fibre)
    (hT : ∀ N (u v : Fibre),
      let a := fixedTotalOccupationSumUnitary P hP (fixedTotalWeightDecode α (hβ.trans hgap.le) u)
      let b := fixedTotalOccupationSumUnitary P hP (fixedTotalWeightCut β hβ N v)
      ⟪v,T N u⟫_ℂ = ∑ n ∈ Finset.range (N+1), fixedTotalLifted M P 0 0 n
        (fixedTotalOccupationSumWave a) (fixedTotalOccupationSumWave b)) :
    ∃ U : Fibre →L[ℂ] Fibre, Tendsto T atTop (𝓝 U) ∧
      (∀ N, ‖T N‖ ≤ C * ∑' n, quarticWeightPrice (α-β) n) ∧
      ‖U‖ ≤ C * ∑' n, quarticWeightPrice (α-β) n := by
  let a (u : Fibre) := fixedTotalOccupationSumUnitary P hP (fixedTotalWeightDecode α (hβ.trans hgap.le) u)
  let b (N : ℕ) (v : Fibre) := fixedTotalOccupationSumUnitary P hP (fixedTotalWeightCut β hβ N v)
  let F (n : ℕ) (u v : Fibre) := fixedTotalLifted M P 0 0 n
    (fixedTotalOccupationSumWave (a u)) (fixedTotalOccupationSumWave (b n v))
  have hb (k N L : ℕ) (hN : k ≤ N) (hL : k ≤ L) (v : Fibre) : b N v k = b L v k := by
    simp only [b, fixedTotalOccupationSumUnitary_apply, fixedTotalWeightCut_apply,
      ite_eq_left hN, ite_eq_left hL]
    rfl
  have hEntry (N : ℕ) (u v : Fibre) :
      ⟪v,T N u⟫_ℂ = ∑ n ∈ Finset.range (N+1), F n u v := by
    rw [hT]
    apply Finset.sum_congr rfl
    intro n hn
    have h : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    apply fixedTotalLifted_congr_ae M 0 0 n P Filter.EventuallyEq.rfl
    change fixedTotalOccupationWave (b N v (0+n)) =ᵐ[_] fixedTotalOccupationWave (b n v (0+n))
    rw [hb (0+n) N n (by omega) (by omega) v]
  refine exists_quarticWeightCount_limit (sub_pos.mpr hgap) hC F T hEntry ?_
  intro n u v
  have hA (m : ℕ) : ‖a u m‖ = Real.exp (-α*m) * ‖u m‖ := by
    dsimp only [a]
    rw [fixedTotalOccupationSumUnitary_apply]
    exact ((fixedTotalOccupationUnitary m P hP).norm_map _).trans
      (norm_fixedTotalWeightDecode_coord α (hβ.trans hgap.le) m u)
  have hB (m : ℕ) : ‖b n v m‖ ≤ Real.exp (β*m) * ‖v m‖ := by
    dsimp only [b]
    rw [fixedTotalOccupationSumUnitary_apply]
    exact ((fixedTotalOccupationUnitary m P hP).norm_map _).le.trans
      (norm_fixedTotalWeightCut_coord_le β hβ n m v)
  refine (hM n (a u) (b n v)).trans ((mul_le_mul_of_nonneg_left (hB (0+n)) (by positivity)).trans_eq ?_)
  rw [hA, quarticWeightPrice,
    congrArg (fun m => ‖u m‖) (Nat.zero_add n), congrArg (fun m => ‖v m‖) (Nat.zero_add n),
    Nat.zero_add, show -(α-β)*(n : ℝ) = -α*n+β*n by ring, Real.exp_add]
  ring

end QG.Scalar.Scattering
