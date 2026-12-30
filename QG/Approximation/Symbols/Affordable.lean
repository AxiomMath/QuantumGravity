import QG.Approximation.Symbols.GramWords
import QG.Approximation.Symbols.Budget

/-! A closed linear space of coefficient tests which admit uniform approximations at arbitrarily small total price. The price function and derivative floor stay fixed through finite linear combinations. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

abbrev Correction (n : ℕ) := List (ℝ × Contraction n)

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def expense (w : Contraction n → ℝ) (l : Correction n) :=
  (l.map fun p => |p.1| * w p.2).sum

def permitted (m : ℕ) (l : Correction n) := ∀ p ∈ l, Floor m p.2

def evaluation (v : Contraction n → X) (l : Correction n) :=
  (l.map fun p => p.1 • v p.2).sum

def times (r : ℝ) (l : Correction n) : Correction n := l.map fun p => (r*p.1,p.2)

theorem unit_expense (l : Correction n) : expense (fun _ => 1) l = blockPrice l := by
  simp [expense,blockPrice]

theorem expense_times (w : Contraction n → ℝ) (r : ℝ) (l : Correction n) :
    expense w (times r l) = |r| * expense w l := by
  induction l with
  | nil => simp [times,expense]
  | cons p l ih =>
    change |r*p.1| * w p.2 + expense w (times r l) = |r| * (|p.1| * w p.2 + expense w l)
    rw [ih,abs_mul,mul_assoc,mul_add]

theorem eval_times (v : Contraction n → X) (r : ℝ) (l : Correction n) :
    evaluation v (times r l) = r • evaluation v l := by
  simp [times,evaluation,List.smul_sum,mul_smul,Function.comp_def]

theorem eval_append (v : Contraction n → X) (l k : Correction n) :
    evaluation v (l ++ k) = evaluation v l + evaluation v k := by
  simp [evaluation]

def Feasible (w : Contraction n → ℝ) (m : ℕ) (v : Contraction n → X) (x : X) (ε : ℝ) :=
  ∃ l : Correction n, permitted m l ∧ expense w l < ε ∧ dist (evaluation v l) x < ε

variable (w : Contraction n → ℝ) (m : ℕ) (v : Contraction n → X)

variable {ι : Type*} (f : Filter ι) (V : ι → Contraction n → X)

def approachable : Submodule ℝ X where
  carrier := {x | ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, Feasible w m (V i) x ε}
  zero_mem' ε he := .of_forall fun _ => ⟨[],by simp [permitted],by simpa [expense],by simpa [evaluation]⟩
  add_mem' {x y} hx hy ε hε := by
    filter_upwards [hx _ (half_pos hε),hy _ (half_pos hε)] with i hi hi'
    obtain ⟨l,hl,el,dl⟩ := hi
    obtain ⟨k,hk,ek,dk⟩ := hi'
    refine ⟨l ++ k,fun p hp => (List.mem_append.mp hp).elim (hl p) (hk p),?_,?_⟩
    · rw [show expense w (l ++ k) = expense w l + expense w k by simp [expense]]
      linarith
    rw [eval_append]
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)
  smul_mem' r x hx ε hε := by
    have hp : 0 < |r| + 1 := by positivity
    filter_upwards [hx _ (div_pos hε hp)] with i hi
    obtain ⟨l,hl,el,dl⟩ := hi
    have hmul (y : ℝ) (hy : y < ε / (|r|+1)) : |r| * y < ε :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy.le (abs_nonneg _)) (by
        rw [← mul_div_assoc,div_lt_iff₀ hp]; nlinarith)
    refine ⟨times r l,?_,by rw [expense_times]; exact hmul _ el,?_⟩
    · intro p hp'
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp'
      exact hl q hq
    rw [eval_times,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
    exact hmul _ dl

theorem approachable_closed : IsClosed (approachable w m f V : Set X) := by
  apply isClosed_of_closure_subset
  intro x hx ε hε
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx _ (half_pos hε)
  filter_upwards [hy _ (half_pos hε)] with i hi
  obtain ⟨l,hl,el,dl⟩ := hi
  refine ⟨l,hl,by linarith,(dist_triangle _ y _).trans_lt ?_⟩
  rw [dist_comm y x]
  linarith

theorem approachable_single {ν : Contraction n} (h : Floor m ν)
    {r : ι → ℝ} (hp : Tendsto r f (𝓝 0)) {x : X}
    (hv : Tendsto (fun i => r i • V i ν) f (𝓝 x)) :
    x ∈ approachable w m f V := by
  intro ε he
  have ht := hp.abs.mul_const (w ν)
  rw [abs_zero,zero_mul] at ht
  filter_upwards [ht.eventually (eventually_lt_nhds he), Metric.tendsto_nhds.mp hv _ he]
    with i hi hi'
  refine ⟨[(r i,ν)],?_,?_,?_⟩
  · rintro p hp'
    obtain rfl := List.mem_singleton.mp hp'
    exact h
  · simpa only [expense,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simpa only [evaluation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

def affordable : Submodule ℝ X := approachable w m (pure ()) (fun _ => v)

theorem affordable_closed : IsClosed (affordable w m v : Set X) :=
  approachable_closed w m (pure ()) fun _ => v

theorem affordable_iff {x : X} :
    x ∈ affordable w m v ↔ ∀ ε : ℝ, 0 < ε → Feasible w m v x ε := Iff.rfl

end QG.Approximation
