import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A fourth-derivative lower bound excludes five uniformly spaced
points of any sufficiently shallow nonnegative sublevel set. -/

noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff

namespace QG.Scalar.Geometry

private theorem exists_iteratedDeriv_zero_of_ordered_zeros (n : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f) {a b : ℝ}
    (p : Fin (n + 1) → ℝ) (hp : StrictMono p)
    (hpI : ∀ i, p i ∈ Icc a b) (hz : ∀ i, f (p i) = 0) :
    ∃ x ∈ Icc a b, iteratedDeriv n f x = 0 := by
  induction n generalizing f with
  | zero =>
    exact ⟨p 0, hpI 0, by simpa using hz 0⟩
  | succ n ih =>
    have hstep (i : Fin (n + 1)) :
        ∃ x ∈ Ioo (p i.castSucc) (p i.succ), deriv f x = 0 :=
      exists_deriv_eq_zero (Fin.strictMono_iff_lt_succ.mp hp i)
        hf.continuous.continuousOn ((hz i.castSucc).trans (hz i.succ).symm)
    choose q hq hq0 using hstep
    have hqm : StrictMono q := Fin.strictMono_iff_lt_succ.mpr fun i =>
      (hq i.castSucc).2.trans (hq i.succ).1
    have hqI (i : Fin (n + 1)) : q i ∈ Icc a b :=
      ⟨(hpI i.castSucc).1.trans (hq i).1.le, (hq i).2.le.trans (hpI i.succ).2⟩
    have hd : ContDiff ℝ n (deriv f) := (by exact_mod_cast hf : ContDiff ℝ (↑n + 1) f).deriv'
    obtain ⟨x, hx, hx0⟩ := ih hd q hqm hqI hq0
    exact ⟨x, hx, by simpa only [iteratedDeriv_succ'] using hx0⟩

private theorem iteratedDeriv_polynomial_eval (n : ℕ) (p : Polynomial ℝ) :
    iteratedDeriv n p.eval = (Polynomial.derivative^[n] p).eval := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun x => Polynomial.deriv _

/-- Five pairwise-separated points in a quartic sublevel set force
a lower bound on its level. -/
theorem fourthDeriv_le_sublevel_of_separated_nodes {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {a b c r v : ℝ} (hr : 0 < r) (hv : 0 ≤ v)
    (h4 : ∀ x ∈ Icc a b, c ≤ iteratedDeriv 4 f x)
    (p : Fin 5 → ℝ) (hp : StrictMono p) (hpI : ∀ i, p i ∈ Icc a b)
    (hGap : ∀ i j, i ≠ j → r ≤ ‖p i - p j‖)
    (hSub : ∀ i, 0 ≤ f (p i) ∧ f (p i) ≤ v) :
    c ≤ 120 * v / r^4 := by
  classical
  let s : Finset (Fin 5) := Finset.univ
  let P := Lagrange.interpolate s p (f ∘ p)
  have hp' : Set.InjOn p s := hp.injective.injOn
  have hP (i : Fin 5) : P.eval (p i) = f (p i) :=
    Lagrange.eval_interpolate_at_node (r := f ∘ p) hp' (by simp [s])
  have hPc : ContDiff ℝ 4 P.eval := by
    simpa using P.contDiff_aeval (𝕜 := ℝ) 4
  obtain ⟨x, hx, hx0⟩ := exists_iteratedDeriv_zero_of_ordered_zeros 4 (hf.sub hPc) p hp hpI
    (fun i => sub_eq_zero.mpr (hP i).symm)
  rw [iteratedDeriv_fun_sub hf.contDiffAt hPc.contDiffAt, sub_eq_zero,
    iteratedDeriv_polynomial_eval] at hx0
  have hdeg : P.degree < s.card := Lagrange.degree_interpolate_lt (r := f ∘ p) hp'
  have hN : s.card = 5 := by simp [s]
  have hEval := Lagrange.eval_iterate_derivative_eq_sum hp' hdeg
    (show (4 : ℕ) < s.card by rw [hN]; decide) x
  simp only [hN, show (5 : ℕ) - (4 + 1) = 0 by decide, Finset.powersetCard_zero,
    Finset.sum_singleton, Finset.prod_empty, mul_one, hP] at hEval
  have hprod (i : Fin 5) : r^4 ≤ ‖∏ j ∈ s.erase i, (p i - p j)‖ := by
    rw [norm_prod]
    have hcard : (s.erase i).card = 4 := by simp [s]
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hr.le) fun j hj =>
      hGap i j (Finset.ne_of_mem_erase hj).symm
  have hfrac (i : Fin 5) : ‖f (p i) / ∏ j ∈ s.erase i, (p i - p j)‖ ≤ v / r^4 := by
    rw [norm_div, Real.norm_of_nonneg (hSub i).1]
    exact div_le_div₀ hv (hSub i).2 (pow_pos hr 4) (hprod i)
  calc
    c ≤ iteratedDeriv 4 f x := h4 x hx
    _ = (Polynomial.derivative^[4] P).eval x := hx0
    _ ≤ ‖(Polynomial.derivative^[4] P).eval x‖ := le_abs_self _
    _ ≤ 120 * v / r^4 := by
      rw [hEval, norm_mul]
      have hh := (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ => hfrac i)
      simp only [Finset.sum_const, hN, nsmul_eq_mul] at hh
      norm_num [Nat.factorial] at *
      exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by ring)

/-- An upper bound on the length of a sublevel set, uniform whenever
the fourth derivative has a positive lower bound. -/
theorem volume_nonnegative_fourthDeriv_sublevel_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {a b c r v : ℝ} (hr : 0 < r) (hv : 0 ≤ v)
    (h4 : ∀ x ∈ Icc a b, c ≤ iteratedDeriv 4 f x)
    (hcr : 120 * v / r^4 < c) :
    volume {x ∈ Icc a b | 0 ≤ f x ∧ f x ≤ v} ≤ ENNReal.ofReal (8 * r) := by
  classical
  let E := {x ∈ Icc a b | 0 ≤ f x ∧ f x ≤ v}
  let Sep (T : Finset ℝ) := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ ‖x - y‖
  have hNo (T : Finset ℝ) (hT : T.card = 5) (hTE : ∀ x ∈ T, x ∈ E)
      (hsep : Sep T) : False := by
    let p (i : Fin 5) : ℝ := T.orderIsoOfFin hT i
    have hp : StrictMono p := (T.orderIsoOfFin hT).strictMono
    have hP (i : Fin 5) : p i ∈ T := (T.orderIsoOfFin hT i).property
    have he (i : Fin 5) : p i ∈ E := hTE (p i) (hP i)
    exact hcr.not_ge (fourthDeriv_le_sublevel_of_separated_nodes hf hr hv h4 p hp
      (fun i => (he i).1) (fun i j hij => hsep _ (hP i) _ (hP j) (hp.injective.ne hij))
      (fun i => (he i).2))
  have hCover : ∃ T : Finset ℝ, T.card ≤ 4 ∧ E ⊆ ⋃ y ∈ T, ball y r := by
    by_contra hbad
    have hGrow (T : Finset ℝ) (hT : T.card ≤ 4) : ∃ x ∈ E, ∀ y ∈ T, r ≤ ‖x - y‖ := by
      have hnot : ¬ E ⊆ ⋃ y ∈ T, ball y r :=
        fun hh => hbad ⟨T, hT, hh⟩
      obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp hnot
      refine ⟨x, hx, fun y hy => le_of_not_gt fun hxy => hnx ?_⟩
      exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, by simpa [mem_ball, dist_eq_norm] using hxy⟩⟩
    have hSets (n : ℕ) (hN : n ≤ 5) :
        ∃ T : Finset ℝ, T.card = n ∧ (∀ x ∈ T, x ∈ E) ∧ Sep T := by
      induction n with
      | zero => exact ⟨∅, rfl, by simp, by simp [Sep]⟩
      | succ n ih =>
        obtain ⟨T, hT, hTE, hsep⟩ := ih (by omega)
        obtain ⟨x, hx, hg⟩ := hGrow T (by omega)
        have hnx : x ∉ T := fun h => hr.not_ge (by simpa using hg x h)
        refine ⟨insert x T, by rw [Finset.card_insert_of_notMem hnx, hT], ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hx
          · exact hTE y hy
        · intro y hy z hz hyz
          simp only [Finset.mem_insert] at hy hz
          rcases hy with hY | hy
          · subst y
            rcases hz with hZ | hz
            · exact (hyz hZ.symm).elim
            · exact hg z hz
          · rcases hz with hZ | hz
            · subst z
              rw [norm_sub_rev]
              exact hg y hy
            · exact hsep y hy z hz hyz
    obtain ⟨T, hT, hTE, hsep⟩ := hSets 5 le_rfl
    exact hNo T hT hTE hsep
  obtain ⟨T, hT, hCov⟩ := hCover
  calc
    volume E ≤ volume (⋃ y ∈ T, ball y r) := measure_mono hCov
    _ ≤ ∑ y ∈ T, volume (ball y r) := measure_biUnion_finset_le _ _
    _ ≤ ENNReal.ofReal (8 * r) := by
      simp only [Real.volume_ball, Finset.sum_const]
      calc
        T.card • ENNReal.ofReal (2 * r) ≤ 4 • ENNReal.ofReal (2 * r) :=
          nsmul_le_nsmul_left zero_le hT
        _ = _ := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ ↑(4 : ℕ))]
          congr 1
          push_cast
          ring

end QG.Scalar.Geometry
