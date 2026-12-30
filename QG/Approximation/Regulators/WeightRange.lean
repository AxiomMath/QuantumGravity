import QG.Approximation.Regulators.EntryOrder

/-! The coercive weight at an intermediate degree is the old weight plus μ times the new highest number power. The same constants cover μ = 0. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {n w w' j u : ℕ} {c C c' C' L G μ : ℝ} {T V : Entries n}
    {d e : Occupation n → ℝ}

def occupationPower (n j : ℕ) : Occupation n → ℝ := fun i => shiftLevel i ^ j

structure StepWeight (d : Occupation n → ℝ) : Prop where
  lower : ∀ i, shiftLevel i ≤ d i
  upper : ∃ u G, 0 < G ∧ ∀ i, d i ≤ G * shiftLevel i ^ (u : ℕ)
  step : ∀ w, ∃ L, 0 ≤ L ∧ ∀ i j, Shift w i j → d i ≤ L * d j

theorem power_weight (n : ℕ) (hj : 1 ≤ j) : StepWeight (occupationPower n j) := by
  refine ⟨fun i => ?_,⟨j,1,zero_lt_one,fun i => by rw [one_mul]; rfl⟩,fun w => ?_⟩
  · simpa only [pow_one,occupationPower] using pow_le_pow_right₀ (shiftLevel_one i) hj
  refine ⟨(1+(w:ℝ))^j,by positivity,fun a b h => ?_⟩
  simpa only [mul_pow,occupationPower] using pow_le_pow_left₀ (shiftLevel_pos _).le h.shiftLevel_mul j

theorem fitted_weight {r : ℕ} {a : ℝ} (hd : WeightControl r a L G d) (hl : 0 ≤ L) :
    StepWeight d :=
  ⟨hd.lower,hd.polynomial,fun w => ⟨_,(Real.exp_pos (2*w*L)).le,fun _ _ h =>
    h.ratio hd.one hd.steps hl⟩⟩

def perturbedWeight (d : Occupation n → ℝ) (j : ℕ) (μ : ℝ) :=
  fun i => d i + μ * shiftLevel i ^ j

structure WeightRange (w u : ℕ) (G L : ℝ) (d : Occupation n → ℝ) : Prop where
  lower : ∀ i, shiftLevel i ≤ d i
  upper : ∀ i, d i ≤ G * shiftLevel i ^ u
  ratio : ∀ i j, Shift w i j → d i ≤ L * d j

theorem StepWeight.uniform (hd : StepWeight d) (w j : ℕ) :
    ∃ (u : ℕ) (G L : ℝ), 1 ≤ u ∧ j ≤ u ∧ 0 < G ∧ 0 ≤ L ∧
      ∀ μ : ℝ, μ ∈ Set.Icc 0 1 → WeightRange w u G L (perturbedWeight d j μ) := by
  obtain ⟨m,K,hk,hg⟩ := hd.upper
  obtain ⟨A,ha,hs⟩ := hd.step w
  let u := max 1 (max m j)
  let L := max A ((1+(w:ℝ))^j)
  have hj : j ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hm : m ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨u,K+1,L,le_max_left _ _,hj,by positivity,ha.trans (le_max_left _ _),fun μ h =>
    ⟨fun i => (hd.lower i).trans (le_add_of_nonneg_right
      (mul_nonneg h.1 (pow_nonneg (shiftLevel_pos i).le _))),fun i => ?_,fun a b hab => ?_⟩⟩
  · rw [add_mul]
    exact add_le_add ((hg i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (shiftLevel_one i) hm) hk.le))
      (mul_le_mul h.2 (pow_le_pow_right₀ (shiftLevel_one i) hj)
        (pow_nonneg (shiftLevel_pos i).le _) zero_le_one)
  unfold perturbedWeight
  rw [mul_add]
  refine add_le_add ((hs a b hab).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) ((shiftLevel_pos b).le.trans (hd.lower b)))) ?_
  rw [mul_left_comm L]
  have hle := pow_le_pow_left₀ (shiftLevel_pos _).le hab.shiftLevel_mul j
  rw [mul_pow] at hle
  exact mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (pow_nonneg (shiftLevel_pos _).le _))) h.1

structure WeightedOrder (w : ℕ) (c C : ℝ) (d : Occupation n → ℝ) (T : Entries n) : Prop where
  width : ∀ i j, T i j ≠ 0 → Shift w i j
  entry : ∀ i j, ‖T i j‖ ≤ C * d j
  floor : ∀ s f, c * (∑ i ∈ s, d i * ‖f i‖ ^ 2) ≤ (finiteMatrixForm s T f f).re

theorem WeightedOrder.coercive (h : WeightedOrder w c C d T)
    (hr : WeightRange w u G L d) (hc : 0 < c) (hC : 0 ≤ C) (hl : 0 ≤ L)
    (ht : ∀ i j, conj (T i j) = T j i) :
    CoerciveMatrix T d ((2*w+1)^n) c C L :=
  ⟨ht,(sparse_of_shift h.width).col,fun i => (shiftLevel_one _).trans (hr.lower i),
    hc,hC,hl,h.entry,fun i j hij => hr.ratio i j (h.width i j hij),h.floor⟩

theorem WeightedOrder.polynomial (h : WeightedOrder w c C d T)
    (hr : WeightRange w u G L d) (hC : 0 ≤ C) (hG : 0 ≤ G) : EntryOrder w u (C*G) T :=
  ⟨mul_nonneg hC hG,h.width,fun i j => (h.entry i j).trans
    ((mul_le_mul_of_nonneg_left (hr.upper j) hC).trans_eq (mul_assoc _ _ _).symm)⟩

end QG.Approximation
