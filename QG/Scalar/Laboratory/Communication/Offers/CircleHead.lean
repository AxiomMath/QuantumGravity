import QG.Scalar.Laboratory.Communication.Offers.CircleOpenedCost
import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows

/-! One finite head of the normalized circle comparison controls all
dates and all rows in the compact set of contractions. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary Means Step Frequency)
open private op_apply_norm_le from QG.Scalar.Laboratory.Communication.Offers.CircleOpenedCost

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {dates : List (ℝ × ℝ)} {C : Circle D 1 ε y g dates}

omit [Fintype ι] in
private theorem circle_column_list_budget (I : Finset ℕ) (u z p q v : ℕ → x.H.E)
    {δ K η : ℝ}
    (hTail : (∑' i : {i // i ∉ I}, ENNReal.ofReal (‖v i‖ ^ 2)) ≤ ENNReal.ofReal (η ^ 2 / 18))
    (hPrep : centreColumnError p q ≤ ENNReal.ofReal (δ ^ 2))
    (hBudget : (2 + 2 * (I.card : ℝ) * K ^ 2) * δ ^ 2 ≤ η ^ 2 / 2)
    (hHead : ∀ i ∈ I, ‖u i - z i‖ ≤ ‖p i - q i‖ + K * δ)
    (hActual : ∀ i, ‖u i‖ ≤ ‖v i‖) (hIdeal : ∀ i, ‖z i‖ ≤ 2 * ‖v i‖) :
    centreColumnError u z ≤ ENNReal.ofReal (η ^ 2) := by
  let f (i : ℕ) := ENNReal.ofReal (‖u i - z i‖ ^ 2)
  let e (i : ℕ) := ENNReal.ofReal (‖p i - q i‖ ^ 2)
  have hFin : (∑ i ∈ I, f i) ≤ ENNReal.ofReal (η ^ 2 / 2) := by
    have hSq (i : ℕ) (hi : i ∈ I) :
        f i ≤ 2 * e i + ENNReal.ofReal (2 * (K * δ) ^ 2) := by
      have h := (pow_le_pow_left₀ (norm_nonneg _) (hHead i hi) 2).trans
        (show (‖p i - q i‖ + K * δ) ^ 2 ≤ 2 * ‖p i - q i‖ ^ 2 + 2 * (K * δ) ^ 2 by
          nlinarith only [sq_nonneg (‖p i - q i‖ - K * δ)])
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    calc
      _ ≤ ∑ i ∈ I, (2 * e i + ENNReal.ofReal (2 * (K * δ) ^ 2)) := Finset.sum_le_sum hSq
      _ = 2 * (∑ i ∈ I, e i) + ENNReal.ofReal ((I.card : ℝ) * (2 * (K * δ) ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp
      _ ≤ 2 * ENNReal.ofReal (δ ^ 2) + ENNReal.ofReal ((I.card : ℝ) * (2 * (K * δ) ^ 2)) := by
        gcongr
        exact (ENNReal.sum_le_tsum I).trans hPrep
      _ = ENNReal.ofReal ((2 + 2 * (I.card : ℝ) * K ^ 2) * δ ^ 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hBudget
  have hRest : (∑' i : {i // i ∉ I}, f i) ≤ ENNReal.ofReal (η ^ 2 / 2) := by
    have hSq (i : ℕ) : f i ≤ 9 * ENNReal.ofReal (‖v i‖ ^ 2) := by
      have hi : ‖u i - z i‖ ≤ 3 * ‖v i‖ := by
        refine (norm_sub_le _ _).trans ((add_le_add (hActual i) (hIdeal i)).trans_eq ?_)
        ring
      refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hi 2)).trans_eq ?_
      rw [show (3 * ‖v i‖) ^ 2 = 9 * ‖v i‖ ^ 2 by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat]
    calc
      _ ≤ ∑' i : {i // i ∉ I}, 9 * ENNReal.ofReal (‖v i‖ ^ 2) :=
        ENNReal.tsum_le_tsum fun i => hSq i
      _ ≤ 9 * ENNReal.ofReal (η ^ 2 / 18) := by rw [ENNReal.tsum_mul_left]; gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
        congr 1
        ring
  change (∑' i, f i) ≤ _
  rw [← ENNReal.sum_add_tsum_compl I f]
  refine (add_le_add hFin hRest).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Fix a finite head and one tolerance before choosing the Fourier rank
or the bank. A bank with a small preparation error and small Haar misses
on the continuous head profiles satisfies both full centre comparisons
on the same circle, including all rows and both orders of dates. -/
theorem circle_centre_errors_eventually (P : Trajectory C) (s : Preset)
    (V : Set (Op x.H)) (hVc : IsCompact V) (hVn : ∀ R ∈ V, ‖R‖ ≤ 1)
    (v : ℕ → x.H.E) (hv : HasSum (fun i => ‖v i‖ ^ 2) 1) {η : ℝ} (hη : 0 < η) :
    ∃ (I : Finset ℕ) (δ : ℝ), 0 < δ ∧
      ∀ᶠ r : ℕ in atTop, ∀ (B : DialBank x r) (d : Op x.H) (hd : IsSelfAdjoint d)
        (_hBlock : blockClock B C d s) (τ : State x.H)
        (_hNorm : ∀ i, ‖τ.vec i‖ = ‖v i‖)
        (_hPrep : centreColumnError τ.vec (fun i => startClock B C s (v i)) ≤ ENNReal.ofReal (δ ^ 2))
        (K : Hilbert) (E : Iso K x.H) (W : Frequency r → Iso K x.H)
        (_hW : OrthogonalFamily ℂ (fun _ => K.E) W)
        (_hComm : ∀ R ∈ V, ∀ k, Commute R (labUncompressedColumn E W k))
        (_hColumn : ∀ k z, B.V s k z = labUncompressedColumn E W k (B.Q z)),
        (∀ z, circleStockMiss B.Q (circleHeadProfiles P I V v z) ≤ δ) →
        (∀ a : CircleDate, centreColumnError (fun i => circleWait d hd (a + 1) (τ.vec i))
          (fun i => circlePreLift P B s a (v i)) ≤ ENNReal.ofReal (η ^ 2)) ∧
        (∀ R ∈ V, ∀ t a : CircleDate,
          centreColumnError (fun i => circleWait d hd (a - t) (R (circleWait d hd (t + 1) (τ.vec i))))
            (fun i => circlePostLift P B s t a R (v i)) ≤ ENNReal.ofReal (η ^ 2)) := by
  let m (i : ℕ) := ENNReal.ofReal (‖v i‖ ^ 2)
  have hm : (∑' i, m i) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hv.summable]
    exact ENNReal.ofReal_ne_top
  have hTailEventually : ∀ᶠ I : Finset ℕ in atTop,
      (∑' i : {i // i ∉ I}, m i) < ENNReal.ofReal (η ^ 2 / 18) :=
    (ENNReal.tendsto_tsum_compl_atTop_zero hm).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨I, hTail⟩ := hTailEventually.exists
  let N := 2 + 2 * (I.card : ℝ) * circleColumnRate C ^ 2
  have hN : 0 < N := by dsimp only [N]; positivity
  let δ := Real.sqrt (η ^ 2 / (2 * N))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hBudget : N * δ ^ 2 ≤ η ^ 2 / 2 := by
    dsimp only [δ]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    exact le_rfl
  refine ⟨I, δ, hδ, ?_⟩
  filter_upwards [circleHeadProfiles_fourier_eventually P I V hVc v hδ,
    (labCircle_weight_tendsto C).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)] with r hF hw
  have hw' : (1 / 2 : ℝ) ≤ C.weight r := hw.le
  intro B d hd hBlock τ hNorm hPrep K E W hW hComm hColumn hStock
  have hPreF (i : ℕ) (hi : i ∈ I) (a : CircleDate) :
      circleFourierMiss r (circlePreProfile P (v i) a) ≤ δ := hF (.inl (⟨i, hi⟩, a))
  have hPreS (i : ℕ) (hi : i ∈ I) (a : CircleDate) :
      circleStockMiss B.Q (circlePreProfile P (v i) a) ≤ δ := hStock (.inl (⟨i, hi⟩, a))
  have hPostF (i : ℕ) (hi : i ∈ I) (R : Op x.H) (hR : R ∈ V) (t a : CircleDate) :
      circleFourierMiss r (circlePostProfile P (v i) R t a) ≤ δ :=
    hF (.inr (((⟨i, hi⟩, ⟨R, hR⟩), t), a))
  have hPostS (i : ℕ) (hi : i ∈ I) (R : Op x.H) (hR : R ∈ V) (t a : CircleDate) :
      circleStockMiss B.Q (circlePostProfile P (v i) R t a) ≤ δ :=
    hStock (.inr (((⟨i, hi⟩, ⟨R, hR⟩), t), a))
  constructor
  · intro a
    refine circle_column_list_budget I _ _ _ _ v hTail.le hPrep hBudget ?_ ?_ ?_
    · intro i hi
      exact circle_pre_column_le P B s d hd hBlock hw' hδ.le (v i) (τ.vec i)
        (hPreF i hi) (hPreS i hi) a
    · intro i
      rw [(circleWait d hd _).norm_map, hNorm i]
    · intro i
      exact circlePreLift_norm_le P B s hw' a (v i)
  · intro R hR t a
    refine circle_column_list_budget I _ _ _ _ v hTail.le hPrep hBudget ?_ ?_ ?_
    · intro i hi
      exact circle_post_column_le P B s d hd hBlock hw' hδ.le (v i) (τ.vec i) R (hVn R hR) t a
        E W hW (hComm R hR) hColumn (hPreF i hi) (hPreS i hi) (hPostF i hi R hR t) (hPostS i hi R hR t)
    · intro i
      rw [(circleWait d hd _).norm_map]
      exact (op_apply_norm_le (hVn R hR) _).trans_eq
        (((circleWait d hd _).norm_map _).trans (hNorm i))
    · intro i
      exact circlePostLift_norm_le P B s hw' t a R (hVn R hR) (v i)

end QG.Scalar.Measurements.Laboratory
