import QG.Approximation.Symbols.Resize
import QG.Approximation.Symbols.Interpolation

/-! All solved layers commute with restriction to smaller rectangles. Restrict the uncollected interpolation error by dropping whole words. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s G S d a b : ℕ} {c : Constants}

theorem resize_word (l : List (Variable (g+s))) :
    resize g s G S (l.map X).prod = 0 ∨
      ∃ v : List (Variable (G+S)), v.length = l.length ∧
        resize g s G S (l.map X).prod = (v.map X).prod := by
  induction l with
  | nil => exact Or.inr ⟨[],rfl,map_one _⟩
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,map_mul]
    rcases resize_letter (g := g) (s := s) (G := G) (S := S) i with hi|⟨j,hj⟩
    · exact Or.inl (by rw [hi,zero_mul])
    rcases ih with ht|⟨v,hv,ht⟩
    · exact Or.inl (by rw [ht,mul_zero])
    exact Or.inr ⟨j::v,by simp [hv],by rw [hj,ht]; rfl⟩

theorem resize_list {p : SymbolPoly (g+s)} (hp : HomogeneousList d p) :
    ∃ v : SymbolPoly (G+S), HomogeneousList d v ∧ coeffNorm v ≤ coeffNorm p ∧
      resize g s G S (symbol p) = symbol v := by
  induction p with
  | nil => exact ⟨[],by simp [HomogeneousList],le_rfl,map_zero _⟩
  | cons a p ih =>
    obtain ⟨v,hv,hn,he⟩ := ih fun b hb => hp b (List.mem_cons_of_mem _ hb)
    rw [symbol_cons,map_add,map_mul,he]
    rcases resize_word (g := g) (s := s) (G := G) (S := S) a.2 with h|⟨l,hl,h⟩
    · exact ⟨v,hv,hn.trans (le_add_of_nonneg_left (abs_nonneg _)),by rw [h,mul_zero,zero_add]⟩
    refine ⟨(a.1,l)::v,?_,add_le_add_right hn _,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h'
      · exact hl.trans (hp a List.mem_cons_self)
      exact hv _ h'
    rw [h,MvPolynomial.algHom_C,symbol_cons]
    rfl

def extendPoint (G S : ℕ) (z : Variable (g+s) → ℂ) (i : Variable (G+S)) :=
  eval z (resize G S g s (X i))

theorem eval_resize (z : Variable (g+s) → ℂ) (A : PhasePoly (G+S)) :
    eval z (resize G S g s A) = eval (extendPoint (g := g) (s := s) G S z) A := by
  have he : (aeval (R := ℂ) z).comp (resize G S g s) =
      aeval (R := ℂ) (extendPoint (g := g) (s := s) G S z) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_eq_eval]
    rfl
  simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun he A

variable (P : WeightedAxes) (C : Chart c) (β : Series)

theorem extend_part (hg : g ≤ G) (hs : s ≤ S) (θ : Box a b)
    (z : Variable (g+s) → ℂ) (f : ℂ → ℝ) (hf : f 0 = 0) :
    part (P.frameAt G S θ) f (extendPoint (g := g) (s := s) G S z) =
      part (P.frameAt g s θ) f z := by
  rw [← P.part_sum,← P.part_sum]
  apply Slot.sum_down hg hs
  · intro i
    rw [Slot.up_read,extendPoint,resize_down,eval_X]
  intro i hi
  rw [extendPoint,resize_missing hi,map_zero,hf,zero_smul]

theorem resize_jet (hg : g ≤ G) (hs : s ≤ S) (θ : Box a b) (d : ℕ)
    (H : PlaneBounds C (liftLinear (P.frameAt G S θ)))
    (h : PlaneBounds C (liftLinear (P.frameAt g s θ))) :
    resize G S g s (jetSymbol P C β G S d θ) = jetSymbol P C β g s d θ := by
  apply MvPolynomial.funext
  intro z
  rw [eval_resize,jetSymbol,jetSymbol,eval_symbol,eval_symbol]
  exact jet_restrict (jetList_spec (analytic_data H β) d) (jetList_spec (analytic_data h β) d)
    (extend_part P hg hs θ z _ rfl) (extend_part P hg hs θ z _ rfl)

theorem resize_layer (hg : g ≤ G) (hs : s ≤ S) (θ : Box a b) (d : ℕ)
    (H : PlaneBounds C (liftLinear (P.frameAt G S θ)))
    (h : PlaneBounds C (liftLinear (P.frameAt g s θ))) :
    resize G S g s (layerSymbol P C β G S d θ) = layerSymbol P C β g s d θ := by
  rw [← component_jet P C β d θ H,resize_component,resize_jet P C β hg hs θ d H h,
    component_jet P C β d θ h]

end QG.Approximation
