import QG.Scalar.Scattering.Collision.Mixed.MixedLogWickFamily
import QG.Scalar.Scattering.Collision.Mixed.MixedShiftGenerator
import QG.Scalar.Scattering.Collision.Generators.TimedDuhamelJetInduction

/-! Strong convergence and timed jet bounds for the shared Wick middle on a log chart. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restTrialPoint from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private mixedAdjustmentProfile_bounded
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustmentRealization

local notation "Op₀" => Op (fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future)

/-- One family of signed middle evolutions on an open log chart.
The group may come from a different physical profile at each point. -/
structure MixedTimedMiddle (c : Constants) (s : Set ℝ)
    (T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
      (restTrialPoint c x).property))
    (G : ∀ x : ℝ, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (restTrialPoint c x)
      (restTrialPoint c x).property)) (D : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ D k
  smooth : ∀ N k, ContDiffOn ℝ (k : ℕ) (fixedTotalTimedSignedGenerator c T N) s
  propagate : ∀ x ∈ s, ∀ t : ℝ, |t| ≤ 1 →
    let da := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) 2 (by norm_num)
    let db := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) 0 le_rfl
    let P := restTrialPoint c x
    ∃ (E : ℕ → Op₀) (U : Op₀),
      (∀ N u, db (E N u) = exp (t • fixedTotalTimedSignedGenerator c T N x) (da u)) ∧
      (∀ u, db (U u) = (fixedTotalRestGroup P P.property (G x)).U t (da u)) ∧
      (∀ N, ‖E N‖ ≤ 2) ∧ ‖U‖ ≤ 2 ∧
      ∀ u, Tendsto (fun N => E N u) atTop (𝓝 (U u))
  bounds : ∀ x ∈ s, ∀ t : ℝ, |t| ≤ 1 → ∀ N k j, j ≤ k →
    FixedTotalTimedJetWeightBound 2 0 (by norm_num) le_rfl
      (iteratedDeriv j (fun y => exp (t • fixedTotalTimedSignedGenerator c T N y)) x) (D k)

private abbrev mixedTimedMiddleTime (c : Constants)
    (T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
      (restTrialPoint c x).property))
    (G : ∀ x : ℝ, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (restTrialPoint c x)
      (restTrialPoint c x).property)) (x : ℝ) : Prop :=
  ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ t : ℝ, |t| ≤ a-b →
    let da := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future)
      a (hb.trans hba.le)
    let db := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) b hb
    let P := restTrialPoint c x
    ∃ (E : ℕ → Op₀) (U : Op₀),
      (∀ N u, db (E N u) = exp (t • fixedTotalTimedSignedGenerator c T N x) (da u)) ∧
      (∀ u, db (U u) = (fixedTotalRestGroup P P.property (G x)).U t (da u)) ∧
      (∀ N, ‖E N‖ ≤ 2) ∧ ‖U‖ ≤ 2 ∧
      ∀ u, Tendsto (fun N => E N u) atTop (𝓝 (U u))

/-- Order-zero propagation and fixed-profile generator prices on one chart
for the same finite cuts and groups. -/
structure MixedLogWickFamily.Prices {A : CollisionData} {c : Constants}
    (F : MixedLogWickFamily A c) (s : Set ℝ) : Prop where
  time : ∀ β : ℝ → ℝ, Measurable β → (∀ t > 0, |β t| ≤ 1) →
    ∀ y ∈ s, mixedTimedMiddleTime c (F.cut β) (F.group β) y
  generator : ∃ C : ℕ → ℝ → ℝ → ℝ, (∀ k b η, 0 ≤ C k b η) ∧
    ∀ β : ℝ → ℝ, Measurable β → ∀ {B : ℝ}, (∀ t > 0, |β t| ≤ B) →
      (∀ k : ℕ, ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio 0)) →
      ∀ M : ℕ → ℝ, (∀ k, 0 ≤ M k) →
      (∀ k l, l ≤ k → ∀ y < 0, ‖iteratedDeriv l (fun z => β (Real.exp z)) y‖ ≤ M k) →
      ∀ y ∈ s, ∀ N (k : ℕ),
        ContDiffAt ℝ k (fixedTotalTimedSignedGenerator c (F.cut β) N) y ∧
        ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ η : ℝ, 0 < η → η ≤ a-b →
          FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
            (iteratedDeriv k (fixedTotalTimedSignedGenerator c (F.cut β) N) y) (C k (M k) η)

set_option maxHeartbeats 1100000 in
private theorem exists_mixedTimedMiddle_of_generator_prices (c : Constants)
    (C : ℝ → ℕ → ℝ) (hC : ∀ η k, 0 ≤ C η k) :
    ∃ L : ℕ → ℝ, ∀ (s : Set ℝ)
      (T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
        (restTrialPoint c x).property))
      (G : ∀ x : ℝ, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (restTrialPoint c x)
        (restTrialPoint c x).property)),
      (∀ x ∈ s, mixedTimedMiddleTime c T G x) →
      (∀ x ∈ s, ∀ N (k : ℕ),
        ContDiffAt ℝ k (fixedTotalTimedSignedGenerator c T N) x ∧
        ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ η : ℝ, 0 < η → η ≤ a-b →
          FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
            (iteratedDeriv k (fixedTotalTimedSignedGenerator c T N) x) (C η k)) →
      MixedTimedMiddle c s T G L := by
  choose Q hQ hDuhamel using fun k => exists_fixedTotal_timedDuhamelJet_weight_bounds k C hC
  let L (k : ℕ) := ∑ j ∈ Finset.range (k+1), Q k j 1
  refine ⟨L,fun s T G hTime hGen => ⟨?_,?_,?_,?_⟩⟩
  · exact fun k => Finset.sum_nonneg fun j _ => hQ k j 1
  · exact fun N k x hx => (hGen x hx N k).1.contDiffWithinAt
  · intro x hx t ht
    exact hTime x hx (a := 2) (b := 0) le_rfl (by norm_num) le_rfl t (by linarith)
  · intro x hx t ht N k j hj
    let K := fixedTotalTimedSignedGenerator c T N
    have hProp {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p) (hp : p ≤ 2) (r : ℝ) (hr : |r| ≤ p-q) :
        FixedTotalTimedJetWeightBound p q (hq.trans hqp.le) hq (exp (r • K x)) 2 := by
      obtain ⟨E,_,hE,_,hEn,_,_⟩ := hTime x hx hq hqp hp r hr
      exact ⟨E N,ContinuousLinearMap.ext (hE N),hEn N⟩
    have hUpper l (_hl : 0 < l) (_hlk : l ≤ k) (η : ℝ) (hη : 0 < η)
        {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p) (hp : p ≤ 2) (hgap : η ≤ p-q) :
        FixedTotalTimedJetWeightBound p q (hq.trans hqp.le) hq (iteratedDeriv l K x) (C η l) :=
      (hGen x hx N l).2 hq hqp hp η hη hgap
    obtain ⟨V,hV,hVn⟩ := hDuhamel k x (hGen x hx N k).1 hProp hUpper j hj 1 zero_lt_one
      (a := 2) (b := 0) le_rfl (by norm_num) le_rfl t (by linarith)
    exact ⟨V,hV,hVn.trans (Finset.single_le_sum (fun i _ => hQ k i 1)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩

/-- The exact middle for a fixed regular trial, with all its timed derivative bounds. -/
theorem MixedLogWickFamily.Prices.exists_middle {A : CollisionData} {c : Constants}
    {F : MixedLogWickFamily A c} {s : Set ℝ} (prices : F.Prices s)
    (_hNeg : ∀ y ∈ s, y < 0) {T₀ : ℝ} (hT₀ : 0 < T₀) (hT₁ : T₀ < 1)
    (r : MixedAdjustmentTrial T₀) (hr : MixedLogRegular r) :
    ∃ D : ℕ → ℝ, MixedTimedMiddle c s (F.cut (mixedAdjustmentProfile r))
      (F.group (mixedAdjustmentProfile r)) D := by
  obtain ⟨C,hC,hPrices⟩ := prices.generator
  let β := mixedAdjustmentProfile r
  have hm : Measurable β := measurable_mixedAdjustmentProfile r
  have hBound : ∀ t > 0, |β t| ≤ 1 := by
    intro t ht
    exact (mixedAdjustmentProfile_bounded hT₀.le r t ht).trans
      (Real.rpow_le_one hT₀.le hT₁.le (by norm_num))
  have hSmooth (k : ℕ) : ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio 0) := by
    dsimp only [β]
    rw [← mixedLogLift_eq r]
    exact (contDiff_infty.mp (mixedLogLift_smooth hr.1) k).contDiffOn
  choose B hB hJets using hr.bounds
  let M (k : ℕ) := (5/2 : ℝ)^k * B k
  have hM (k : ℕ) : 0 ≤ M k := mul_nonneg (by positivity) (hB k)
  have hβJet (k l : ℕ) (hl : l ≤ k) (y : ℝ) (hy : y < 0) :
      ‖iteratedDeriv l (fun z => β (Real.exp z)) y‖ ≤ M k := by
    dsimp only [β]
    rw [← mixedLogLift_eq r]
    have hExp : Real.exp ((3/2 : ℝ)*y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hy.le)
    exact ((mixedLogLift_jets hr.1 k (hB k) (hJets k) l hl y).1).trans
      (mul_le_of_le_one_right (hM k) hExp)
  obtain ⟨L,hL⟩ := exists_mixedTimedMiddle_of_generator_prices c
    (fun η k => C k (M k) η) (fun η k => hC k (M k) η)
  exact ⟨L,hL s (F.cut β) (F.group β) (prices.time β hm hBound)
    (hPrices β hm hBound hSmooth M hM hβJet)⟩

set_option maxHeartbeats 1400000 in
/-- One timed price works for every shifted regular trial with the prescribed
bound on lower jets, on any admissible open germ. -/
theorem MixedLogWickFamily.Prices.exists_shifted_middle {A : CollisionData} {c : Constants}
    {F : MixedLogWickFamily A c} {s : Set ℝ} (prices : F.Prices s)
    (hCharge : OrderedChargeEquation c A)
    (hRatio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) (hR : ∀ d, A.R d ≤ Real.exp (-2))
    (hs : IsOpen s)
    (hChart : ∀ y ∈ s, Real.exp y ≤ fixedTotalTimedQuarticCap A ∧ y < 0)
    (hOrd : ∀ y ∈ s, ∀ M, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ)
      (restTrialPoint c y) (restTrialPoint c y).property M)
    (j : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ L : ℕ → ℝ, ∀ {T₀ : ℝ}, T₀ < 1 → ∀ (r : MixedAdjustmentTrial T₀), MixedLogRegular r →
      (∀ i < j, ∀ y, ‖iteratedDeriv i (mixedAdjustmentLogProfile r) y‖ ≤ D) →
      ∀ x ∈ s, ∀ V : Set ℝ, IsOpen V → V ⊆ s →
        (∀ y ∈ V, |y-x| < 1 ∧ ∀ t > 0, |mixedAdjustmentShift r j (y-x) t| ≤ 1) →
        MixedTimedMiddle c V (fun z => F.cut (mixedAdjustmentShift r j (z-x)) z)
          (fun z => F.group (mixedAdjustmentShift r j (z-x)) z) L := by
  obtain ⟨C,hC,hPrices⟩ := prices.generator
  obtain ⟨Q,hQ,hShift⟩ := exists_mixedShiftGenerator_prices A c hCharge hRatio hRs hR
    s hs hChart hOrd F.cut
    (fun β hm _ hB y _ => F.pairing β hm hB y) C hC hPrices j D hD
  obtain ⟨L,hL⟩ := exists_mixedTimedMiddle_of_generator_prices c
    (fun η k => Q k η) (fun η k => hQ k η)
  refine ⟨L,?_⟩
  intro T₀ hT₀ r hr hLow x hx V hV hVs hGerm
  let β (z : ℝ) := mixedAdjustmentShift r j (z-x)
  refine hL V (fun z => F.cut (β z) z) (fun z => F.group (β z) z) ?_ ?_
  · intro y hy a b hb hba ha t ht
    have hm : Measurable (β y) := mixedLogLift_measurable (hr.shift_continuous j (y-x))
    exact prices.time (β y) hm (hGerm y hy).2 y (hVs hy) hb hba ha t ht
  · exact hShift hT₀ r hr hLow x hx V hV hVs hGerm

end QG.Scalar.Scattering
