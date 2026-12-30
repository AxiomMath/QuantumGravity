import QG.Geometry.Constraints.WeightedEvaluation
import Mathlib.Analysis.Normed.Operator.Extend

/-! Weighted completions for the flat end. The offset d corresponds to the exponent −3/4−d.
We take the maximum over all ordered derivatives before comparing with the sum that counts
sorted tuples once. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

scoped instance four_ge_one : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Four := ↥(Lp ℝ 4 (volume : Measure Space3))
abbrev Orders (s : ℕ) := Σ n : Fin (s+1), Fin n.val → Axis

def weightedL4 (d : ℕ) : Test →L[ℝ] Four :=
  SchwartzMap.toLpCLM ℝ ℝ 4 volume ∘L weightTest d

def componentNorm (d : ℕ) (f : Test) : ℝ := ‖weightedL4 d f‖

def bracket (x : Space3) := Real.sqrt (1 + ‖x‖^2)

theorem one_le_bracket (x : Space3) : 1 ≤ bracket x := Real.one_le_sqrt.mpr (by simp)

theorem bracket_pos (x : Space3) : 0 < bracket x := zero_lt_one.trans_le (one_le_bracket x)

theorem coord_le_bracket (x : Space3) (i : Axis) : ‖x i‖ ≤ bracket x := by
  apply (PiLp.norm_apply_le x i).trans
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem bracket_sq (x : Space3) : bracket x ^ 2 = 1 + ‖x‖^2 := Real.sq_sqrt (by positivity)

theorem weightTest_nat (d : ℕ) (f : Test) :
    ⇑(weightTest d f) = fun x => bracket x ^ d * f x := by
  funext x
  rw [weightTest_apply, Real.rpow_natCast]
  rfl

theorem weightedL4_ae (d : ℕ) (f : Test) :
    ⇑(weightedL4 d f) =ᵐ[volume] fun x => bracket x ^ d * f x := by
  rw [← weightTest_nat]
  exact ((weightTest d f).memLp 4 volume).coeFn_toLp

theorem memLp_weighted (d : ℕ) (f : Test) :
    MemLp (fun x => bracket x ^ d * f x) 4 volume := by
  rw [← weightTest_nat]
  exact (weightTest d f).memLp 4 volume

theorem componentNorm_eq (d : ℕ) (f : Test) :
    componentNorm d f = (eLpNorm (fun x => bracket x ^ d * f x) 4 volume).toReal := by
  change ‖(weightTest d f).toLp 4 volume‖ = _
  rw [SchwartzMap.norm_toLp, weightTest_nat]

theorem componentNorm_zero (f : Test) : componentNorm 0 f = (eLpNorm f 4 volume).toReal := by
  simp [componentNorm_eq]

theorem componentNorm_nonneg (d : ℕ) (f : Test) : 0 ≤ componentNorm d f := norm_nonneg _

theorem componentNorm_mono {d e : ℕ} (h : d ≤ e) (f : Test) :
    componentNorm d f ≤ componentNorm e f := by
  rw [componentNorm_eq, componentNorm_eq]
  apply ENNReal.toReal_mono (memLp_weighted e f).eLpNorm_ne_top
  apply eLpNorm_mono (memLp_weighted d f).aestronglyMeasurable
  intro x
  simp only [norm_mul, norm_pow, Real.norm_of_nonneg (bracket_pos x).le]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_bracket x) h) (norm_nonneg _)

def allDerivatives (s d : ℕ) : Test →L[ℝ] (Orders s → Four) :=
  .pi fun a => weightedL4 (d + a.1.val) ∘L testDerivatives (List.ofFn a.2)

def sobolevRange (s d : ℕ) : Submodule ℝ (Orders s → Four) :=
  (LinearMap.range (allDerivatives s d).toLinearMap).topologicalClosure

abbrev Sob (s d : ℕ) := ↥(sobolevRange s d)

instance sobComplete (s d : ℕ) : CompleteSpace (Sob s d) := by
  have : IsClosed (sobolevRange s d : Set (Orders s → Four)) :=
    Submodule.isClosed_topologicalClosure _
  exact IsClosed.completeSpace_coe

def includeTest (s d : ℕ) : Test →L[ℝ] Sob s d :=
  (allDerivatives s d).codRestrict (sobolevRange s d) fun f =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ f)

theorem dense_tests (s d : ℕ) : DenseRange (includeTest s d) := by
  intro y
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact y.property

variable {s d : ℕ}

theorem includeTest_norm_le {f : Test} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a : List Axis, a.length ≤ s →
      componentNorm (d+a.length) (testDerivatives a f) ≤ r) : ‖includeTest s d f‖ ≤ r := by
  change ‖allDerivatives s d f‖ ≤ r
  rw [pi_norm_le_iff_of_nonneg hr]
  rintro ⟨n, a⟩
  have hn := h (List.ofFn a) (by simpa using Nat.le_of_lt_succ n.isLt)
  rw [List.length_ofFn] at hn
  exact hn

theorem derivative_le_norm (s d : ℕ) (f : Test) {a : List Axis} (h : a.length ≤ s) :
    componentNorm (d+a.length) (testDerivatives a f) ≤ ‖includeTest s d f‖ := by
  have he := norm_le_pi_norm (allDerivatives s d f) ⟨⟨a.length, Nat.lt_succ_of_le h⟩, a.get⟩
  change componentNorm (d+a.length) (testDerivatives (List.ofFn a.get) f) ≤ _ at he
  rwa [List.ofFn_get] at he

theorem component_le_norm (s d : ℕ) (f : Test) :
    componentNorm d f ≤ ‖includeTest s d f‖ :=
  derivative_le_norm s d f (a := []) (Nat.zero_le _)

theorem testDerivatives_append (a b : List Axis) (f : Test) :
    testDerivatives (a ++ b) f = testDerivatives a (testDerivatives b f) := by
  induction a with
  | nil => rfl
  | cons i a ih => exact congrArg (testD i) ih

theorem includeTest_norm_mono {s' d' : ℕ} (hs : s' ≤ s) (hd : d' ≤ d) (f : Test) :
    ‖includeTest s' d' f‖ ≤ ‖includeTest s d f‖ := by
  apply includeTest_norm_le (norm_nonneg _)
  intro a ha
  exact (componentNorm_mono (Nat.add_le_add_right hd a.length) _).trans
    (derivative_le_norm s d f (ha.trans hs))

theorem testD_le_norm (s d : ℕ) (f : Test) (i : Axis) :
    ‖includeTest s (d+1) (testD i f)‖ ≤ ‖includeTest (s+1) d f‖ := by
  apply includeTest_norm_le (norm_nonneg _)
  intro a ha
  have h := derivative_le_norm (s+1) d f (a := a ++ [i]) (by simp [ha])
  rw [testDerivatives_append, List.length_append, List.length_singleton,
    ← Nat.add_assoc, Nat.add_right_comm d] at h
  exact h

end QG.Geometry
