import QG.Approximation.Symbols.Columns
import QG.Approximation.Symbols.Separated

/-! A target coefficient may depend only on the shapes of its occurring species. The other factor is the constant one. Work in the full ordered coefficient table. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {g s n a b : ℕ}

def datum (z : Grid n g s) : C(Box a b,ℝ) →L[ℝ] Table n g s a b :=
  ContinuousLinearMap.single ℝ (fun _ => C(Box a b,ℝ)) z

theorem datum_same (z : Grid n g s) (f : C(Box a b,ℝ)) : datum z f z = f :=
  Pi.single_eq_same _ _

theorem datum_other {z y : Grid n g s} (h : y ≠ z) (f : C(Box a b,ℝ)) : datum z f y = 0 :=
  Pi.single_eq_of_ne h _

def present (z : Grid n g s) (q : Bool) :=
  ∃ i, scalarField (z i).field = q

def respects (z : Grid n g s) (f : C(Box a b,ℝ)) :=
  ∀ θ η : Box a b, (present z false → θ.1 = η.1) →
    (present z true → θ.2 = η.2) → f θ = f η

def blank (b : ℕ) : Shape b := fun _ => ⟨0,by constructor <;> simp⟩

def marked (z : Grid n g s) := ∃ F : Pattern n, ordering z F

def basic (D : ShapeFlow) (n g s a b : ℕ) : Set (Table n g s a b) :=
  {u | ∃ z : Grid n g s, marked z ∧ ∃ d e : ℕ,
    (0 < d → present z false) ∧ (0 < e → present z true) ∧
    ∃ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0:ℝ) 1,
    u = datum z (separated (directional D a x ^ d) (directional D b y ^ e))}

theorem basic_complete (D : ShapeFlow) {M : Submodule ℝ (Table n g s a b)}
    (hc : IsClosed (M : Set (Table n g s a b))) (hm : basic D n g s a b ⊆ M)
    {z : Grid n g s} (hz : marked z) {f : C(Box a b,ℝ)} (hf : respects z f) :
    datum z f ∈ M := by
  have hn : (Ioo (0:ℝ) 1).Nonempty := ⟨1/2,by norm_num⟩
  by_cases hg : present z false
  · by_cases hs : present z true
    · let U := datum (a := a) (b := b) z
      refine two_directions D Subset.rfl isOpen_Ioo hn Subset.rfl isOpen_Ioo hn
        (M := M.comap U.toLinearMap) (hc.preimage U.continuous) ?_ f
      exact fun d e x hx y hy => hm ⟨z,hz,d,e,fun _ => hg,fun _ => hs,x,hx,y,hy,rfl⟩
    let U := (datum z).comp (tensorCoeff a b)
    let g : C(Shape a,ℝ) := ⟨fun θ => f (θ,blank b),f.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
    have he : U g = datum z f := by
      change datum z (tensorCoeff a b g) = _
      congr 1
      ext θ
      exact hf _ _ (fun _ => rfl) (fun h => (hs h).elim)
    rw [← he]
    refine directional_total D Subset.rfl isOpen_Ioo hn (M := M.comap U.toLinearMap)
      (hc.preimage U.continuous) ?_ g
    intro d x hx
    refine hm ⟨z,hz,d,0,fun _ => hg,by simp,x,hx,_,hn.choose_spec,?_⟩
    change datum z (tensorCoeff a b _) = _
    congr 1
    ext p
    rw [separated_apply,pow_zero,ContinuousMap.one_apply,mul_one]
    rfl
  let U := (datum z).comp (scalarCoeff a b)
  let g : C(Shape b,ℝ) := ⟨fun θ => f (blank a,θ),f.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  have he : U g = datum z f := by
    change datum z (scalarCoeff a b g) = _
    congr 1
    ext θ
    exact hf _ _ (fun h => (hg h).elim) (fun _ => rfl)
  rw [← he]
  by_cases hs : present z true
  · refine directional_total D Subset.rfl isOpen_Ioo hn (M := M.comap U.toLinearMap)
      (hc.preimage U.continuous) ?_ g
    intro d x hx
    refine hm ⟨z,hz,0,d,by simp,fun _ => hs,_,hn.choose_spec,x,hx,?_⟩
    change datum z (scalarCoeff a b _) = _
    congr 1
    ext p
    rw [separated_apply,pow_zero,ContinuousMap.one_apply,one_mul]
    rfl
  have h1 : datum z (1 : C(Box a b,ℝ)) ∈ M := by
    refine hm ⟨z,hz,0,0,by simp,by simp,_,hn.choose_spec,_,hn.choose_spec,?_⟩
    congr 1
    ext p
    simp [separated_apply]
  rw [he,show f = f (blank a,blank b) • (1 : C(Box a b,ℝ)) by
    ext p
    rw [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact hf _ _ (fun h => (hg h).elim) (fun h => (hs h).elim),map_smul]
  exact M.smul_mem _ h1

end QG.Approximation
