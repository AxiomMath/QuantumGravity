import QG.Canonical.StationSources
import Mathlib.Order.Interval.Finset.Nat

/-! A fixed inner bump has a fixed margin and its sampled normalization
is bounded by a constant times P^(-1/2). -/

noncomputable section

open scoped Classical Topology
open Filter Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Find a uniform lower zero margin from the topological support of the bump. -/
theorem pilot_sample_margin {f : ℝ → ℝ} (hs : tsupport f ⊆ Ioo 0 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ (∀ t ≤ ε, f t = 0) ∧ ∀ t ≥ 1, f t = 0 := by
  have h0 : (0 : ℝ) ∉ tsupport f := fun h => lt_irrefl _ (hs h).1
  obtain ⟨η, hη, hnear⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport f).isOpen_compl.mem_nhds h0)
  refine ⟨min (η / 2) 1, lt_min (by positivity) zero_lt_one, min_le_right _ _, ?_, ?_⟩
  · intro t ht
    by_contra h
    have hm := hs (subset_tsupport f h)
    have hb : t ∈ Metric.ball 0 η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hm.1.le]
      linarith [ht.trans (min_le_left (η / 2) 1)]
    exact (hnear hb) (subset_tsupport f h)
  · intro t ht
    by_contra h
    exact not_le_of_gt (hs (subset_tsupport f h)).2 ht

private theorem pilot_bump_positive_interval {f : ℝ → ℝ} (hc : Continuous f)
    (hne : ∃ t ∈ Ioo (0 : ℝ) 1, f t ≠ 0) :
    ∃ l u σ : ℝ, 0 < l ∧ l < u ∧ u < 1 ∧ 0 < σ ∧
      ∀ t ∈ Icc l u, σ ≤ |f t| := by
  obtain ⟨t, ht, hft⟩ := hne
  let σ : ℝ := |f t| / 2
  have hσ : 0 < σ := by dsimp only [σ]; exact half_pos (abs_pos.mpr hft)
  have htσ : σ < |f t| := by dsimp only [σ]; linarith [abs_pos.mpr hft]
  have hs : {s | σ < |f s|} ∩ Ioo (0 : ℝ) 1 ∈ 𝓝 t :=
    ((isOpen_lt continuous_const hc.abs).inter isOpen_Ioo).mem_nhds ⟨htσ, ht⟩
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hi : Icc (t - η / 2) (t + η / 2) ⊆ {s | σ < |f s|} ∩ Ioo (0 : ℝ) 1 := by
    intro r hr
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [hr.1]
    · linarith [hr.2]
  have hl : t - η / 2 ∈ Icc (t - η / 2) (t + η / 2) := left_mem_Icc.mpr (by linarith)
  have hu : t + η / 2 ∈ Icc (t - η / 2) (t + η / 2) := right_mem_Icc.mpr (by linarith)
  exact ⟨_, _, σ, (hi hl).2.1, by linarith, (hi hu).2.2, hσ, fun r hr => (hi hr).1.le⟩

private theorem pilot_sample_square_sum_ge {f : ℝ → ℝ} {l u σ : ℝ}
    (hl : 0 < l) (hlu : l < u) (hu : u < 1) (hσ : 0 < σ)
    (hbound : ∀ t ∈ Icc l u, σ ≤ |f t|) {P : ℕ} (hP : 0 < (P : ℝ))
    (hlarge : 4 ≤ (P : ℝ) * (u - l)) :
    (P : ℝ) * ((u - l) / 2 * σ ^ 2) ≤ ∑ p : Fin P, f ((p.val : ℝ) / P) ^ 2 := by
  let low : ℕ := ⌈(P : ℝ) * l⌉₊
  let high : ℕ := ⌊(P : ℝ) * u⌋₊
  have hlow : (low : ℝ) < P * l + 1 := Nat.ceil_lt_add_one (by positivity)
  have hhigh : (P : ℝ) * u < (high : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : low ≤ high := by
    exact_mod_cast (show (low : ℝ) ≤ high by linarith)
  have hcount : (P : ℝ) * ((u - l) / 2) ≤ ((Finset.Ico low high).card : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub hle]
    linarith
  have hhighP : high ≤ P := Nat.floor_le_of_le (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.le hP.le)
  have hsubset : Finset.Ico low high ⊆ Finset.range P := fun p hp =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hp).2.trans_le hhighP)
  rw [Fin.sum_univ_eq_sum_range (fun p : ℕ => f ((p : ℝ) / P) ^ 2)]
  calc
    _ ≤ ((Finset.Ico low high).card : ℝ) * σ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ = ∑ _p ∈ Finset.Ico low high, σ ^ 2 := by simp
    _ ≤ ∑ p ∈ Finset.Ico low high, f ((p : ℝ) / P) ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hp
      have hpL : (P : ℝ) * l ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hlo)
      have hpH : (p : ℝ) ≤ P * u :=
        (show (p : ℝ) ≤ high by exact_mod_cast hhi.le).trans (Nat.floor_le (mul_nonneg hP.le (hl.trans hlu).le))
      have hpI : (p : ℝ) / P ∈ Icc l u := by
        exact ⟨(le_div_iff₀ hP).mpr (by simpa [mul_comm] using hpL),
          (div_le_iff₀ hP).mpr (by simpa [mul_comm] using hpH)⟩
      simpa only [sq_abs] using pow_le_pow_left₀ hσ.le (hbound _ hpI) 2
    _ ≤ ∑ p ∈ Finset.range P, f ((p : ℝ) / P) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p _ _ => sq_nonneg _)

/-- For one fixed continuous bump with a nonzero value inside the unit
interval, every normalized positive scale on sufficiently fine grids
has size at most B₀ / sqrt(P). -/
theorem pilot_sample_normalization {f : ℝ → ℝ} (hc : Continuous f)
    (hne : ∃ t ∈ Ioo (0 : ℝ) 1, f t ≠ 0) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ P₀ : ℕ, ∀ P ≥ P₀, ∀ B : ℝ, 0 < B →
      (∑ p : Fin P, (B * f ((p.val : ℝ) / P)) ^ 2) = 1 →
        B ≤ B₀ / Real.sqrt P := by
  obtain ⟨l, u, σ, hl, hlu, hu, hσ, hbound⟩ := pilot_bump_positive_interval hc hne
  let K := (u - l) / 2 * σ ^ 2
  have hK : 0 < K := by dsimp only [K]; positivity
  let B₀ := (Real.sqrt K)⁻¹
  have hB₀ : 0 < B₀ := inv_pos.mpr (Real.sqrt_pos.mpr hK)
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (4 / (u - l))
  refine ⟨B₀, hB₀, P₀, fun P hP B hB hn => ?_⟩
  have hthreshold : 4 / (u - l) < (P : ℝ) := hP₀.trans_le (by exact_mod_cast hP)
  have hlarge := (div_lt_iff₀ (sub_pos.mpr hlu)).mp hthreshold
  have hP' : (0 : ℝ) < P := (by positivity : 0 ≤ 4 / (u - l)).trans_lt hthreshold
  have hsum := pilot_sample_square_sum_ge hl hlu hu hσ hbound hP' hlarge.le
  have hs : B ^ 2 * ((P : ℝ) * K) ≤ 1 := by
    calc
      _ ≤ B ^ 2 * ∑ p : Fin P, f ((p.val : ℝ) / P) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = 1 := by simpa only [mul_pow, ← Finset.mul_sum] using hn
  have hBsq : (B * Real.sqrt P * Real.sqrt K) ^ 2 ≤ 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP'.le, Real.sq_sqrt hK.le, mul_assoc]
    exact hs
  have hprod : B * Real.sqrt P * Real.sqrt K ≤ 1 := by nlinarith
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hP')).mpr
  change B * Real.sqrt P ≤ (Real.sqrt K)⁻¹
  rw [← one_div]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hK)).mpr hprod

end QG.Scalar.Measurements.Stations
