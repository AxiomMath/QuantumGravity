import QG.Cutoffs.Radial

/-! Relative bound on the full Hermite core. Absorb the finite
beginning by the first radial power in the tail. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {hbar : ℝ} {n : ℕ} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}
    {P : Expansion n}

namespace RadialTests

variable (R : RadialTests hh U P)

def truncation (i : ℕ) (m : Occupation n) := (∑ l ∈ Finset.range i, R.part l m) + 1

def correction (i : ℕ) (p : CorePoly n) :=
  P.evenSum hh U (R.K+i) p - core hh U (weight hh U (R.truncation i) p)

theorem correctionZero (p : CorePoly n) :
    R.correction 0 p = P.evenSum hh U R.K p - core hh U p := by
  have h : R.truncation 0 = fun _ => 1 := by funext m; simp [truncation]
  rw [correction, h, weight_one, Module.End.one_apply, Nat.add_zero]

theorem correctionStep (p : CorePoly n) (i : ℕ) {a : Occupation n → ℝ} (ha : R.part i ≤ a) :
    dist (R.correction i p) (R.correction (i+1) p) ≤
      dyadic (i+4) * ‖core hh U (weight hh U a p)‖ := by
  have ht : R.truncation (i+1) = fun m => R.truncation i m + R.part i m := by
    funext m
    rw [truncation, truncation, Finset.sum_range_succ, add_right_comm]
  have h := R.error i p
  rw [dist_comm,dist_eq_norm,correction,correction,ht,weight_add,LinearMap.add_apply,map_add,
    ← Nat.add_assoc, show ∀ x y z t : H.E, x - (y+z) - (t-y) = x-t-z by intros; abel]
  apply h.trans
  have hd : dyadic (R.K+i+1+4) ≤ dyadic (i+4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact mul_le_mul hd (weight_norm_le hh U (a := R.part i) (fun m => by
    rw [abs_of_nonneg (R.partNonneg i m)]; exact ha m) p)
    (norm_nonneg _) (by unfold dyadic; positivity)

theorem correctionLimit (p : CorePoly n) :
    Tendsto (fun i => R.correction i p) atTop
      (𝓝 (P.action hh U p - core hh U (weight hh U R.diagonal p))) := by
  have ht : Tendsto (fun i => 2*(R.K+i)) atTop atTop :=
    tendsto_atTop_mono (fun i => show id i ≤ 2*(R.K+i) by dsimp; omega) tendsto_id
  have hw (m) : Tendsto (fun i => R.truncation i m) atTop (𝓝 (R.diagonal m)) :=
    (R.summable m).hasSum.tendsto_sum_nat.add_const _
  exact ((P.jetLimit hh U p).comp ht).sub (weightLimit hh U hw p)

theorem tailBound (p : CorePoly n) (k : ℕ) {a : Occupation n → ℝ}
    (ha : ∀ i < k, R.part i ≤ a) :
    dist (R.correction 0 p) (R.correction k p) ≤ 1/8 * ‖core hh U (weight hh U a p)‖ := by
  let t := ‖core hh U (weight hh U a p)‖
  have hs : HasSum (fun i => dyadic (i+4) * t) (1/8 * t) := by
    simp only [dyadic,pow_add]
    convert ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_right ((1/2)^4)).mul_right t using 1
    norm_num
  apply (dist_le_range_sum_of_dist_le (f := fun j => R.correction j p)
    (d := fun j => dyadic (j+4) * t) k (fun {j} hj => R.correctionStep p j (ha j hj))).trans
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ fun _ _ => by unfold dyadic t; positivity

theorem initialBound (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Occupation n → ℝ, (∀ m, R.part 0 m + c ≤ a m) →
      ∀ p, ‖R.correction 0 p‖ ≤ 1/4 * ‖core hh U (weight hh U a p)‖ := by
  let q := P.jet (2*R.K)
  obtain ⟨a,ha,hD⟩ := R.contribution hn 0
  obtain ⟨C,hC,hp⟩ := polyQuant_norm_bound hh U R.K
  let M := C * coeffNorm q + 1
  have hM : 0 ≤ M := add_nonneg (mul_nonneg hC.le (coeffNorm_nonneg _)) zero_le_one
  obtain ⟨c,hc,hx⟩ := absorb_power R.K hM ha (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨c,hc,fun f hf p => ?_⟩
  have h₁ := weight_norm_le hh U (a := fun _ => 1) (b := powerWeight R.K) (fun m => by
    rw [abs_one,powerWeight]
    exact one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg (level m)))) p
  rw [weight_one, Module.End.one_apply] at h₁
  have h₂ := weight_norm_scaled_le hh U (a := powerWeight R.K)
    (b := f) (s := M) (t := 1/4) (by norm_num) (fun m => by
      rw [abs_of_nonneg (mul_nonneg hM (powerWeight_pos _ _).le)]
      exact (hx (1+level m) (by positivity)).trans
        (mul_le_mul_of_nonneg_left ((add_le_add_left (hD m) c).trans (hf m)) (by norm_num))) p
  rw [abs_of_nonneg hM] at h₂
  rw [correctionZero]
  refine (norm_sub_le _ _).trans (le_trans ?_ h₂)
  dsimp only [M]
  rw [add_mul, one_mul]
  exact add_le_add (hp q (P.jetDegree _) p) h₁

/-- One shift works through every late truncation, with any additional
nonnegative diagonal in the comparison. -/
theorem through (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, 0 < k → ∀ a : Occupation n → ℝ, (∀ i < k, R.part i ≤ a) →
      ∀ p, ‖R.correction k p‖ ≤
        1/2 * ‖core hh U (weight hh U a p) + (c : ℂ) • core hh U p‖ := by
  obtain ⟨c,hc,hi⟩ := R.initialBound hn
  refine ⟨c,hc,fun k hk a ha p => ?_⟩
  let f := fun m => a m + c
  have h := hi f (fun m => add_le_add_left (ha 0 hk m) _) p
  have he := R.tailBound p k (a := f) (fun i hl m =>
    (ha i hl m).trans (le_add_of_nonneg_right hc.le))
  rw [dist_comm,dist_eq_norm] at he
  rw [← weight_shift]
  apply (norm_le_norm_sub_add _ (R.correction 0 p)).trans
  change _ ≤ 1/2 * ‖core hh U (weight hh U f p)‖
  linarith [norm_nonneg (core hh U (weight hh U f p))]

/-- Relative smallness on every Hermite sum. The shift and the
discarded beginning may depend on the site. -/
theorem small (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ p, ‖P.action hh U p - core hh U (weight hh U R.diagonal p)‖ ≤
      1/2 * ‖core hh U (weight hh U R.diagonal p) + (c : ℂ) • core hh U p‖ := by
  obtain ⟨c,hc,hi⟩ := R.through hn
  refine ⟨c,hc,fun p => le_of_tendsto (R.correctionLimit p).norm ?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact hi k hk _ (fun i _ => R.below i) p

end RadialTests
end QG.Cutoffs
