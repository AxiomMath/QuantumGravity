import QG.ScalarModel.Observables
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! A finite Lipschitz partition for the hard annulus. -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Function NNReal

namespace QG.Scalar.Scattering

open ScalarModel

private theorem lateTent_card (I : Finset Space3) {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1)
    (hCenter : ∀ p ∈ I, ‖p‖ ≤ 1)
    (hSep : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → μ/2 ≤ ‖p-q‖) :
    (I.card : ℝ) ≤ 512/μ^3 := by
  let r := μ/4
  let K := Real.pi * 4 / 3
  let U := ⋃ p ∈ I, ball p r
  have hr : 0 < r := by dsimp only [r]; positivity [hμ.1]
  have hK : 0 < K := by dsimp only [K]; positivity
  have hDisjoint : Set.Pairwise (I : Set Space3) (Disjoint on fun p => ball p r) := by
    intro p hp q hq hpq
    apply ball_disjoint_ball
    rw [dist_eq_norm, show r+r = μ/2 by dsimp only [r]; ring]
    exact hSep p hp q hq hpq
  have hInside : U ⊆ ball (0 : Space3) 2 := by
    refine iUnion₂_subset fun p hp => ball_subset_ball' ?_
    rw [dist_zero_right]
    have h := hCenter p hp
    dsimp only [r]
    linarith only [h, hμ.2]
  have hVol (p : Space3) {s : ℝ} (hs : 0 ≤ s) :
      (volume : Measure Space3) (ball p s) = ENNReal.ofReal (s^3*K) := by
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hs,
      ← ENNReal.ofReal_mul (pow_nonneg hs _)]
  have hCompare : ENNReal.ofReal ((I.card : ℝ)*(r^3*K)) ≤ ENNReal.ofReal (2^3*K) := by
    calc
      _ = (volume : Measure Space3) U := by
        rw [show U = ⋃ p ∈ I, ball p r from rfl,
          measure_biUnion_finset hDisjoint (fun _ _ => measurableSet_ball),
          ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp only [hVol _ hr.le, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
      _ ≤ (volume : Measure Space3) (ball (0 : Space3) 2) := measure_mono hInside
      _ = _ := hVol _ (by norm_num)
  have hReal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2^3*K)).mp hCompare
  have hCancel : (I.card : ℝ)*r^3 ≤ 2^3 :=
    le_of_mul_le_mul_right (by simpa only [mul_assoc] using hReal) hK
  apply (le_div_iff₀ (pow_pos hμ.1 _)).mpr
  calc
    (I.card : ℝ)*μ^3 = 64*((I.card : ℝ)*r^3) := by dsimp only [r]; ring
    _ ≤ 64*(2 : ℝ)^3 := mul_le_mul_of_nonneg_left hCancel (by norm_num)
    _ = _ := by norm_num

private theorem lateTent_net {δ B μ : ℝ} (hB : B ≤ 1) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    ∃ I : Finset Space3, (I.card : ℝ) ≤ 512/μ^3 ∧
      (∀ p ∈ I, ‖p‖ ∈ Icc (2*δ) B) ∧
      (∀ x : Space3, ‖x‖ ∈ Icc (2*δ) B → ∃ p ∈ I, ‖x-p‖ ≤ μ/2) := by
  classical
  let A : Set Space3 := {x | ‖x‖ ∈ Icc (2*δ) B}
  let ε : ℝ≥0 := ⟨μ/2, div_nonneg hμ.1.le (by norm_num)⟩
  have hA : IsCompact A := by
    refine (isCompact_closedBall (0 : Space3) B).of_isClosed_subset ?_
      (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
    exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hε : 0 < ε := div_pos hμ.1 (by norm_num)
  obtain ⟨T, _, hT, hCover⟩ := Metric.exists_finite_isCover_of_isCompact
    (ε := ε/2) (by positivity) hA
  have hPacking : Metric.packingNumber ε A ≠ ⊤ := by
    apply ne_of_lt
    have hTwo : 2*(ε/2) = ε := by ring
    calc
      _ ≤ Metric.externalCoveringNumber (ε/2) A := by
        simpa only [hTwo] using Metric.packingNumber_two_mul_le_externalCoveringNumber (ε/2) A
      _ ≤ T.encard := hCover.externalCoveringNumber_le_encard
      _ < ⊤ := hT.encard_lt_top
  let N := Metric.maximalSeparatedSet ε A
  have hSub : N ⊆ A := Metric.maximalSeparatedSet_subset
  have hFin : N.Finite := Set.encard_ne_top_iff.mp
    (fun h => hPacking ((Metric.encard_maximalSeparatedSet hPacking).symm.trans h))
  have hSeparated : Metric.IsSeparated ε N := Metric.isSeparated_maximalSeparatedSet
  have hNet : Metric.IsCover ε A N := Metric.isCover_maximalSeparatedSet hPacking
  let I := hFin.toFinset
  have hCenter (p : Space3) (hp : p ∈ I) : ‖p‖ ∈ Icc (2*δ) B := hSub (hFin.mem_toFinset.mp hp)
  refine ⟨I, lateTent_card I hμ (fun p hp => (hCenter p hp).2.trans hB) ?_, hCenter, ?_⟩
  · intro p hp q hq hpq
    have h := hSeparated (hFin.mem_toFinset.mp hp) (hFin.mem_toFinset.mp hq) hpq
    change (ε : ℝ≥0∞) < edist p q at h
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
    exact ((ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hpq)).mp h).le.trans_eq (dist_eq_norm _ _)
  · intro x hx
    obtain ⟨p, hp, hDist⟩ := by
      simpa only [mem_iUnion, exists_prop, Metric.mem_closedBall] using hNet.subset_iUnion_closedBall hx
    exact ⟨p, hFin.mem_toFinset.mpr hp, (dist_eq_norm _ _).symm.trans_le hDist⟩

private theorem lateTent_ratio {a b d e r : ℝ} (hr : 0 < r) (hd : r ≤ d) (he : r ≤ e)
    (hb : b/e ∈ Icc (0 : ℝ) 1) : |a/d-b/e| ≤ (|a-b|+|d-e|)/r := by
  have hd₀ := hr.trans_le hd
  have he₀ := hr.trans_le he
  rw [show a/d-b/e = (a-b)/d + ((e-d)/d)*(b/e) by field_simp [hd₀.ne', he₀.ne']; ring]
  calc
    _ ≤ |(a-b)/d| + |((e-d)/d)*(b/e)| := abs_add_le _ _
    _ ≤ |a-b|/d + |e-d|/d := by
      rw [abs_mul, abs_div (a-b), abs_div (e-d), abs_of_pos hd₀, abs_of_nonneg hb.1]
      exact add_le_add le_rfl (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hd₀.le) hb.2)
    _ = (|a-b|+|d-e|)/d := by rw [abs_sub_comm e d, add_div]
    _ ≤ _ := div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) hr hd

/-- A partition of unity on the hard annulus with localized Lipschitz weights. -/
theorem late_tent : ∃ C ≥ (0 : ℝ), ∀ {δ B μ : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → B ≤ 1 →
    μ ∈ Ioc (0 : ℝ) δ → ∃ (I : Finset Space3) (χ : Space3 → Space3 → ℝ),
      (I.card : ℝ) ≤ C/μ^3 ∧
      (∀ p ∈ I, ‖p‖ ∈ Icc (2*δ) B ∧ (∀ x, χ p x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x y, |χ p x - χ p y| ≤ (C/μ^4)*‖x-y‖) ∧ (∀ x, χ p x ≠ 0 → ‖x-p‖ ≤ μ)) ∧
      (∀ x, ∑ p ∈ I, χ p x ≤ 1) ∧
      (∀ x, ‖x‖ ∈ Icc (2*δ) B → ∑ p ∈ I, χ p x = 1) := by
  refine ⟨1026, by norm_num, ?_⟩
  intro δ B μ hδ hB hμ
  have hμ₁ : μ ∈ Ioc (0 : ℝ) 1 := ⟨hμ.1, hμ.2.trans hδ.2⟩
  have hHalf : 0 < μ/2 := div_pos hμ.1 (by norm_num)
  obtain ⟨I, hCard, hCenter, hCover⟩ := lateTent_net (δ := δ) hB hμ₁
  let f (p x : Space3) := max 0 (μ-‖x-p‖)
  let S (x : Space3) := ∑ p ∈ I, f p x
  let d (x : Space3) := max (μ/2) (S x)
  let χ (p x : Space3) := f p x / d x
  have hf₀ (p x) : 0 ≤ f p x := le_max_left _ _
  have hHalf_le (x) : μ/2 ≤ d x := le_max_left _ _
  have hd₀ (x) : 0 < d x := hHalf.trans_le (hHalf_le x)
  have hS_le (x) : S x ≤ d x := le_max_right _ _
  have hχBounds (p) (hp : p ∈ I) (x) : χ p x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (hf₀ p x) (hd₀ x).le, (div_le_iff₀ (hd₀ x)).mpr ?_⟩
    rw [one_mul]
    exact (Finset.single_le_sum (fun z _ => hf₀ z x) hp).trans (hS_le x)
  have hfLip (p x y) : |f p x - f p y| ≤ ‖x-y‖ := by
    have hMax := abs_max_sub_max_le_abs (μ-‖x-p‖) (μ-‖y-p‖) (0 : ℝ)
    rw [show μ - ‖x-p‖ - (μ - ‖y-p‖) = ‖y-p‖ - ‖x-p‖ by ring, abs_sub_comm ‖y-p‖] at hMax
    have hNorm := abs_norm_sub_norm_le (x-p) (y-p)
    rw [show (x-p)-(y-p) = x-y by abel] at hNorm
    rw [max_comm (μ-‖x-p‖) 0, max_comm (μ-‖y-p‖) 0] at hMax
    exact hMax.trans hNorm
  have hdLip (x y) : |d x - d y| ≤ (I.card : ℝ)*‖x-y‖ := by
    have hMax := abs_max_sub_max_le_abs (S x) (S y) (μ/2)
    calc
      _ ≤ |S x - S y| := by simpa only [d, max_comm (μ/2)] using hMax
      _ = |∑ p ∈ I, (f p x - f p y)| := by dsimp only [S]; rw [Finset.sum_sub_distrib]
      _ ≤ ∑ p ∈ I, |f p x - f p y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ I, ‖x-y‖ := Finset.sum_le_sum fun p _ => hfLip p x y
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hPrice : (1 + (I.card : ℝ))/(μ/2) ≤ 1026/μ^4 := by
    have hCard' := (le_div_iff₀ (pow_pos hμ.1 3)).mp hCard
    have hμ₃ : μ^3 ≤ 1 := pow_le_one₀ hμ.1.le hμ₁.2
    apply (le_div_iff₀ (pow_pos hμ.1 4)).mpr
    calc
      _ = 2*(μ^3 + (I.card : ℝ)*μ^3) := by field_simp [hμ.1.ne']
      _ ≤ _ := by linarith only [hCard', hμ₃]
  have hTotal (x) : (∑ p ∈ I, χ p x) = S x/d x := by
    simp only [χ, S, Finset.sum_div]
  refine ⟨I, χ, hCard.trans (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hμ.1.le _)),
    ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hCenter p hp, hχBounds p hp, ?_, ?_⟩
    · intro x y
      calc
        _ ≤ (|f p x - f p y| + |d x - d y|)/(μ/2) :=
          lateTent_ratio hHalf (hHalf_le x) (hHalf_le y) (hχBounds p hp y)
        _ ≤ (‖x-y‖ + (I.card : ℝ)*‖x-y‖)/(μ/2) :=
          div_le_div_of_nonneg_right (add_le_add (hfLip p x y) (hdLip x y)) hHalf.le
        _ = ((1 + (I.card : ℝ))/(μ/2))*‖x-y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)
    · intro x hn
      by_contra! hx
      exact hn (by simp only [χ, f, max_eq_left (sub_nonpos.mpr hx.le), zero_div])
  · intro x
    rw [hTotal, div_le_iff₀ (hd₀ x), one_mul]
    exact hS_le x
  · intro x hx
    obtain ⟨p, hp, hDist⟩ := hCover x hx
    have hWeight : μ/2 ≤ f p x := (show μ/2 ≤ μ-‖x-p‖ by linarith only [hDist]).trans
      (le_max_right _ _)
    have hS : μ/2 ≤ S x := hWeight.trans (Finset.single_le_sum (fun z _ => hf₀ z x) hp)
    have hDen : d x = S x := max_eq_right hS
    rw [hTotal, hDen, div_self (hHalf.trans_le hS).ne']

end QG.Scalar.Scattering
