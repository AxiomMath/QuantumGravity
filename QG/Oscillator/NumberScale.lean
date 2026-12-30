import QG.Oscillator.Number
import QG.Oscillator.Comparison

/-! Integer powers of one plus the number operator in occupation coordinates. -/

noncomputable section

open MeasureTheory
open scoped Topology

namespace QG.Oscillator

open ScalarModel Spectral

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

/-- The k-th power of one plus the number operator, on the maximal spectral domain. -/
def numberOp (k : ℕ) : PartialOp H := (number hh U).power (k : ℝ)

theorem numberOp_eq (k : ℕ) :
    numberOp hh U k = (basisSpectrum (occupationBasis hh U) (powerWeight k)).operator := by
  let b := occupationBasis hh U
  let l : Occupation n → ℝ := fun m => level m
  let f : ℝ → ℂ := fun e => ((1 + e)^k : ℝ)
  have hf : Measurable f := by unfold f; fun_prop
  apply Recognition.graphExt
  intro v w
  change Graph ((basisResolution b l).mult fun e => ((1 + e) ^ (k : ℝ) : ℝ)) v w ↔ _
  simp_rw [Real.rpow_natCast]
  rw [basisGraph b l hf v w, basisOperator]
  rfl

theorem numberOp_graph (k : ℕ) (v w : H.E) :
    Graph (numberOp hh U k) v w ↔
      ∀ m, (occupationBasis hh U).repr w m =
        (powerWeight k m : ℂ) * (occupationBasis hh U).repr v m := by
  rw [numberOp_eq]
  exact basisOperator _ _ _ _

theorem numberOp_closed (k : ℕ) : (numberOp hh U k).IsClosed := by
  rw [numberOp_eq]
  exact multClosed _ Recognition.freqMeas

theorem numberOp_core (k : ℕ) (v w : H.E) :
    Graph (numberOp hh U k) v w ↔ (v, w) ∈ closure (Set.range fun p =>
      (core hh U p, core hh U (weight hh U (powerWeight k) p))) := by
  rw [numberOp_eq]
  exact weight_core hh U _ v w

theorem numberOp_poly (k : ℕ) (p : CorePoly n) :
    Graph (numberOp hh U k) (core hh U p) (core hh U (weight hh U (powerWeight k) p)) := by
  rw [numberOp_eq]
  exact weight_graph hh U _ p

theorem numberOp_zero (v w : H.E) : Graph (numberOp hh U 0) v w ↔ w = v := by
  rw [numberOp_graph]
  simp only [powerWeight, pow_zero, Complex.ofReal_one, one_mul]
  refine ⟨fun h => (occupationBasis hh U).repr.injective (Subtype.ext (funext h)), ?_⟩
  rintro rfl m
  rfl

/-- Pointwise domination of the absolute labels gives domain inclusion and a norm bound. -/
theorem weight_graph_dominated {a b : Occupation n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hab : ∀ m, |a m| ≤ C * |b m|) {v w : H.E}
    (hw : Graph (basisSpectrum (occupationBasis hh U) b).operator v w) :
    ∃ y, Graph (basisSpectrum (occupationBasis hh U) a).operator v y ∧ ‖y‖ ≤ C * ‖w‖ := by
  let B := occupationBasis hh U
  let f (m : Occupation n) := ‖Recognition.freq (a m) * B.repr v m‖ ^ 2
  let g (m : Occupation n) := ‖Recognition.freq (b m) * B.repr v m‖ ^ 2
  have hle (m : Occupation n) : f m ≤ C ^ 2 * g m := by
    simp only [f, g, Recognition.freq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← mul_pow, ← mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hab m) (norm_nonneg _)) 2
  have hwSum := (basisMoment B b Recognition.freqMeas hw).mul_left (C ^ 2)
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hwSum.summable
  obtain ⟨y, hy⟩ := graphExists.mp ((basisDomain B a Recognition.freqMeas v).mpr hf)
  have hySum := basisMoment B a Recognition.freqMeas hy
  have hyLe := hySum.summable.tsum_le_tsum hle hwSum.summable
  change (∑' m, f m) ≤ ∑' m, C ^ 2 * g m at hyLe
  change HasSum f (‖y‖ ^ 2) at hySum
  change HasSum (fun m => C ^ 2 * g m) (C ^ 2 * ‖w‖ ^ 2) at hwSum
  rw [hySum.tsum_eq, hwSum.tsum_eq, ← mul_pow] at hyLe
  exact ⟨y, hy, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hyLe⟩

/-- Splitting an integer order gives precisely the two successive maximal graph actions. -/
theorem numberOp_add (i j : ℕ) (v w : H.E) :
    Graph (numberOp hh U (i + j)) v w ↔
      ∃ y, Graph (numberOp hh U j) v y ∧ Graph (numberOp hh U i) y w := by
  have hmul (m : Occupation n) :
      (powerWeight (i + j) m : ℂ) = (powerWeight i m : ℂ) * (powerWeight j m : ℂ) := by
    rw [powerWeight, pow_add, Complex.ofReal_mul]
    rfl
  constructor
  · intro h
    have hle (m : Occupation n) : |powerWeight j m| ≤ 1 * |powerWeight (i + j) m| := by
      rw [abs_of_pos (powerWeight_pos _ _), abs_of_pos (powerWeight_pos _ _), one_mul]
      exact pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.le_add_left _ _)
    obtain ⟨y, hy, _⟩ := weight_graph_dominated hh U zero_le_one hle
      (by simpa only [numberOp_eq] using h)
    have hy' : Graph (numberOp hh U j) v y := by simpa only [numberOp_eq] using hy
    refine ⟨y, hy', (numberOp_graph hh U i y w).mpr fun m => ?_⟩
    rw [(numberOp_graph hh U j v y).mp hy' m, ← mul_assoc, ← hmul]
    exact (numberOp_graph hh U (i + j) v w).mp h m
  · rintro ⟨y, hy, hw⟩
    refine (numberOp_graph hh U (i + j) v w).mpr fun m => ?_
    rw [hmul, mul_assoc, ← (numberOp_graph hh U j v y).mp hy m]
    exact (numberOp_graph hh U i y w).mp hw m

theorem numberGraph_norm_le (k : ℕ) {v y : H.E} (hy : Graph (numberOp hh U k) v y) : ‖v‖ ≤ ‖y‖ := by
  have hle (m : Occupation n) : |powerWeight 0 m| ≤ (1 : ℝ) * |powerWeight k m| := by
    rw [abs_of_pos (powerWeight_pos _ _), abs_of_pos (powerWeight_pos _ _), one_mul]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.zero_le _)
  obtain ⟨v', hv', hnorm⟩ := weight_graph_dominated hh U zero_le_one hle
    (by simpa only [numberOp_eq] using hy)
  have hv₀ : Graph (numberOp hh U 0) v v' := by rwa [numberOp_eq]
  simpa only [(numberOp_zero hh U _ _).mp hv₀, one_mul] using hnorm

end QG.Oscillator
