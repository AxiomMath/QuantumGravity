import QG.Geometry.Constraints.Arity

/-! The total Taylor truncations themselves are compatible as the
cutoff grows. Earlier arities continue to contribute at all higher
degrees of the new cutoff. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {c : Constants} {C : Chart c} {g s k d D j : ℕ} {B : Resolution g s}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : E →ₗ[ℝ] Label}

def blockValue (C : Chart c) (L : E →ₗ[ℝ] Label)
    (l : List (ℝ × Contraction j)) (y : E) : ℝ :=
  (l.map fun a => a.1 * ∫ x, a.2.density C (L y) x).sum

namespace PlaneBounds

variable (H : PlaneBounds C L)
include H

theorem block_analytic (l : List (ℝ × Contraction j)) (h : ∀ _a ∈ l, 2 ≤ j) :
    AnalyticAt ℝ (blockValue C L l) 0 :=
  analytic_list_sum (fun a ha => analyticAt_const.fun_mul (H.integral a.2 (h a ha)).2)

theorem block_vanishes (l : List (ℝ × Contraction j)) (h : ∀ _a ∈ l, 2 ≤ j) (hk : k < j) :
    iteratedFDeriv ℝ k (blockValue C L l) 0 = 0 := by
  induction l with
  | nil => exact congrFun iteratedFDeriv_fun_zero 0
  | cons a l ih =>
    have hj := h a (by simp)
    have h' := fun b hb => h b (List.mem_cons_of_mem a hb)
    change iteratedFDeriv ℝ k ((a.1 • (fun y => ∫ x, a.2.density C (L y) x)) +
      blockValue C L l) 0 = 0
    have hu := (H.integral a.2 hj).2
    have ha : AnalyticAt ℝ (a.1 • (fun y => ∫ x, a.2.density C (L y) x)) 0 :=
      (analyticAt_const (v := a.1)).fun_smul hu
    rw [iteratedFDeriv_add_apply ha.contDiffAt (H.block_analytic l h').contDiffAt,
      iteratedFDeriv_const_smul_apply hu.contDiffAt, H.vanishes a.2 hj hk, ih h', smul_zero, add_zero]

theorem restriction (b : Series) (d : ℕ) :
    AnalyticAt ℝ (fun y => b.germ C d (L y)) 0 := by
  apply H.energy.fun_add
  apply Finset.analyticAt_fun_sum
  intro j _
  apply H.block_analytic
  intro a ha
  by_contra! hj
  rw [b.protect j (by omega)] at ha
  exact List.not_mem_nil ha

/-- The same derivatives below a cutoff can be read off every later
solved germ. There is no upper degree on the earlier blocks. -/
theorem compatible (b : Series) (hk : k ≤ d) (hd : d ≤ D) :
    iteratedFDeriv ℝ k (fun y => b.germ C D (L y)) 0 =
      iteratedFDeriv ℝ k (fun y => b.germ C d (L y)) 0 := by
  induction D, hd using Nat.le_induction with
  | base => rfl
  | succ D hD ih =>
    have hj (a) (ha : a ∈ b.coeff (D+1)) : 2 ≤ D+1 := by
      by_contra! h
      rw [b.protect _ (by omega)] at ha
      exact List.not_mem_nil ha
    have he : (fun y => b.germ C (D+1) (L y)) =
        (fun y => b.germ C D (L y)) + blockValue C L (b.coeff (D+1)) := by
      funext y
      rw [Pi.add_apply, Series.germ, Finset.sum_range_succ, ← add_assoc]
      rfl
    rw [he, iteratedFDeriv_add_apply (H.restriction b D).contDiffAt
      (H.block_analytic _ hj).contDiffAt, H.block_vanishes _ hj (by omega), add_zero, ih]

theorem protected_coeff (b : Series) (hk : k ≤ 4) (hD : k ≤ D) :
    iteratedFDeriv ℝ k (fun y => b.germ C D (L y)) 0 =
      iteratedFDeriv ℝ k (fun y => C.energy (L y)) 0 := by
  rw [H.compatible b le_rfl hD, germ_protected b C hk]

end PlaneBounds

theorem taylorList_congr {n : ℕ} {f h : Phase n → ℝ}
    (he : ∀ k < d, iteratedFDeriv ℝ k f 0 = iteratedFDeriv ℝ k h 0) :
    taylorList f d = taylorList h d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [taylorList, taylorList, ih (fun k hk => he k (by omega))]
    simp only [homogeneous, he d (by omega)]

theorem taylorList_prefix {n : ℕ} (f : Phase n → ℝ) (hd : d ≤ D) :
    taylorList f d <+: taylorList f D := by
  induction D, hd using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ D _ ih =>
    rw [taylorList]
    exact ih.trans (List.prefix_append _ _)

theorem jetList_prefix (H : PlaneBounds C (liftLinear B)) (b : Series) (hd : d ≤ D) :
    jetList C b B d <+: jetList C b B D := by
  have he : taylorList (fun y => b.germ C D (liftLabel B y)) (d+1) = jetList C b B d :=
    taylorList_congr (fun k hk => H.compatible b (Nat.le_of_lt_succ hk) hd)
  rw [← he]
  exact taylorList_prefix _ (Nat.succ_le_succ hd)

theorem protected_prefix (H : PlaneBounds C (liftLinear B)) (b : Series) (hD : 4 ≤ D) :
    taylorList (fun y => C.energy (liftLabel B y)) 5 <+: jetList C b B D := by
  have he := jetList_prefix H b hD
  rwa [jetList, germ_protected b C le_rfl] at he

theorem jetList_succ (H : PlaneBounds C (liftLinear B)) (b : Series) (d : ℕ) :
    jetList C b B (d+1) = jetList C b B d ++
      homogeneous (fun y => b.germ C (d+1) (liftLabel B y)) (d+1) := by
  rw [jetList, taylorList, jetList]
  exact congrArg (· ++ _) (taylorList_congr fun k hk =>
    H.compatible b (Nat.le_of_lt_succ hk) (Nat.le_succ d))

end QG.Geometry
