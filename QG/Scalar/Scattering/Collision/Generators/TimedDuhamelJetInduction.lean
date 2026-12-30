import QG.Scalar.Scattering.Collision.Generators.TimedDuhamelJetWeight

/-! Finite-order timed derivative bounds from one family of generator prices. -/

noncomputable section
open Set NormedSpace

namespace QG.Scalar.Scattering
open ScalarModel

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀

set_option maxHeartbeats 1000000 in
/-- Generator prices at prescribed positive weight gaps and the timed
order-zero bound give all finite-order propagator prices. The constants
are uniform over the cutoffs and other choices entering the generator,
whenever the displayed hypotheses hold with the same prices. -/
theorem exists_fixedTotal_timedDuhamelJet_weight_bounds (m : ℕ) (C : ℝ → ℕ → ℝ)
    (hC : ∀ η l, 0 ≤ C η l) :
    ∃ D : ℕ → ℝ → ℝ, (∀ k δ, 0 ≤ D k δ) ∧
      ∀ {K : ℝ → Op₀} (x : ℝ), ContDiffAt ℝ m K x →
        (∀ {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p), p ≤ 2 →
          ∀ r : ℝ, |r| ≤ p-q →
            FixedTotalTimedJetWeightBound p q (hq.trans hqp.le) hq (exp (r • K x)) 2) →
        (∀ l, 0 < l → l ≤ m → ∀ η : ℝ, 0 < η → ∀ {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p),
          p ≤ 2 → η ≤ p-q →
            FixedTotalTimedJetWeightBound p q (hq.trans hqp.le) hq (iteratedDeriv l K x) (C η l)) →
        ∀ j ≤ m, ∀ δ : ℝ, 0 < δ →
          ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ t : ℝ, |t| + δ ≤ a-b →
            FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
              (iteratedDeriv j (fun y => exp (t • K y)) x) (D j δ) := by
  induction m with
  | zero =>
    refine ⟨fun _ _ => 2,by norm_num,?_⟩
    intro K x _ hProp _ j hj δ hδ a b hb hba ha t ht
    have h := Nat.eq_zero_of_le_zero hj
    subst j
    simpa only [iteratedDeriv_zero] using hProp hb hba ha t (by linarith)
  | succ m ih =>
    obtain ⟨D,hD,hInd⟩ := ih
    let top (δ : ℝ) := 8 * C (δ/4) (m+1) +
      4 * (∑ l ∈ (Finset.range (m+1)).erase 0, ((m+1).choose l : ℝ) * C (δ/4) l * D (m+1-l) (δ/2))
    let D' (k : ℕ) (δ : ℝ) := if k = m+1 then top δ else D k δ
    have hSum (δ : ℝ) :
        0 ≤ ∑ l ∈ (Finset.range (m+1)).erase 0, ((m+1).choose l : ℝ) * C (δ/4) l * D (m+1-l) (δ/2) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC _ _)) (hD _ _)
    have hTop (δ : ℝ) : 0 ≤ top δ := by
      unfold top
      exact add_nonneg (mul_nonneg (by norm_num) (hC _ _)) (mul_nonneg (by norm_num) (hSum δ))
    have hD' (k : ℕ) (δ : ℝ) : 0 ≤ D' k δ := by
      unfold D'
      split
      · exact hTop δ
      · exact hD k δ
    refine ⟨D',hD',?_⟩
    intro K x hK hProp hGen j hj δ hδ a b hb hba ha t ht
    have hOld := hInd x (hK.of_le (by exact_mod_cast Nat.le_succ m)) hProp
      (fun l hl hlm => hGen l hl (hlm.trans (Nat.le_succ m)))
    by_cases h : j = m+1
    · subst j
      have hStep := fixedTotal_timedDuhamelJet_weight_bound_step (Nat.zero_lt_succ m) hK hδ
        (C (δ/4)) (fun k => D k (δ/2)) (hC _) (fun k => hD k _) hProp
        (fun l hl hlm => hGen l hl hlm (δ/4) (by positivity))
        (fun k _ hk => hOld k (Nat.lt_succ_iff.mp hk) (δ/2) (by positivity)) hb hba ha t ht
      obtain ⟨V,hV,hVn⟩ := hStep
      refine ⟨V,hV,hVn.trans ?_⟩
      have ht₂ : |t| ≤ 2 := by linarith
      simp only [D',ite_eq_left rfl,top]
      refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (hC _ _))
        (mul_le_mul_of_nonneg_right (by linarith) (hSum δ))
    · have hjm : j ≤ m := by omega
      simpa only [D',ite_eq_right h] using hOld j hjm δ hδ hb hba ha t ht

end QG.Scalar.Scattering
