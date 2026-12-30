import QG.Approximation.Symbols.Directional

/-! Independent tensor and scalar boxes. Each separated term uses a single direction for each species. Neither open interval must include an endpoint. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {a b : ℕ} {M : Submodule ℝ C(Shape a × Shape b,ℝ)}

def tensorCoeff (a b : ℕ) : C(Shape a,ℝ) →L[ℝ] C(Shape a × Shape b,ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨Prod.fst,continuous_fst⟩

def scalarCoeff (a b : ℕ) : C(Shape b,ℝ) →L[ℝ] C(Shape a × Shape b,ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨Prod.snd,continuous_snd⟩

def separated (u : C(Shape a,ℝ)) (v : C(Shape b,ℝ)) :=
  tensorCoeff a b u * scalarCoeff a b v

theorem separated_apply (u : C(Shape a,ℝ)) (v : C(Shape b,ℝ)) (p : Shape a × Shape b) :
    separated u v p = u p.1 * v p.2 := rfl

def jointCoordinate (a b : ℕ) : ℕ ⊕ ℕ → C(Shape a × Shape b,ℝ)
  | .inl i => tensorCoeff a b (shapeCoordinate a i)
  | .inr j => scalarCoeff a b (shapeCoordinate b j)

theorem joint_separation (x y : Shape a × Shape b) (h : x ≠ y) :
    ∃ i, jointCoordinate a b i x ≠ jointCoordinate a b i y := by
  by_cases hf : x.1 = y.1
  · obtain ⟨i,hi⟩ := separate_shape b x.2 y.2 fun he => h (Prod.ext hf he)
    exact ⟨.inr i,hi⟩
  obtain ⟨i,hi⟩ := separate_shape a x.1 y.1 hf
  exact ⟨.inl i,hi⟩

theorem joint_product (a b d : ℕ) (t : Fin d → ℕ ⊕ ℕ) :
    ∃ u v, ∏ i, jointCoordinate a b (t i) = separated (a := a) (b := b) u v := by
  induction d with
  | zero => exact ⟨1,1,by ext; simp [separated_apply]⟩
  | succ d ih =>
    obtain ⟨u,v,he⟩ := ih (fun i => t i.succ)
    rw [Fin.prod_univ_succ,he]
    cases t 0 with
    | inl i =>
      refine ⟨shapeCoordinate a i * u,v,?_⟩
      ext p
      change shapeCoordinate a i p.1 * (u p.1 * v p.2) = shapeCoordinate a i p.1 * u p.1 * v p.2
      rw [mul_assoc]
    | inr i =>
      refine ⟨u,shapeCoordinate b i * v,?_⟩
      ext p
      change shapeCoordinate b i p.2 * (u p.1 * v p.2) = u p.1 * (shapeCoordinate b i p.2 * v p.2)
      rw [mul_left_comm]

theorem separated_total (hc : IsClosed (M : Set C(Shape a × Shape b,ℝ)))
    (hm : ∀ (u : C(Shape a,ℝ)) (v : C(Shape b,ℝ)), separated u v ∈ M)
    (z : C(Shape a × Shape b,ℝ)) : z ∈ M := by
  refine products_total (jointCoordinate a b) joint_separation hc (fun d t => ?_) z
  obtain ⟨u,v,he⟩ := joint_product a b d t
  rw [he]
  exact hm u v

theorem two_directions (D : ShapeFlow) {s t : Set ℝ}
    (hs : s ⊆ Ioo 0 1) (hos : IsOpen s) (hns : s.Nonempty)
    (ht : t ⊆ Ioo 0 1) (hot : IsOpen t) (hnt : t.Nonempty)
    (hc : IsClosed (M : Set C(Shape a × Shape b,ℝ)))
    (hm : ∀ d e : ℕ, ∀ x ∈ s, ∀ y ∈ t, separated (directional D a x ^ d)
      (directional D b y ^ e) ∈ M) (z : C(Shape a × Shape b,ℝ)) : z ∈ M := by
  refine separated_total hc (fun u v => ?_) z
  let F := (ContinuousLinearMap.mul ℝ _ (tensorCoeff a b u)).comp (scalarCoeff a b)
  refine directional_total D ht hot hnt (M := M.comap F.toLinearMap)
    (hc.preimage F.continuous) (fun e y hy => ?_) v
  let G := (ContinuousLinearMap.mul ℝ _ (scalarCoeff a b (directional D b y ^ e))).comp
    (tensorCoeff a b)
  change tensorCoeff a b u * scalarCoeff a b (directional D b y ^ e) ∈ M
  rw [mul_comm]
  refine directional_total D hs hos hns (M := M.comap G.toLinearMap)
    (hc.preimage G.continuous) (fun d x hx => ?_) u
  change scalarCoeff a b (directional D b y ^ e) * tensorCoeff a b (directional D a x ^ d) ∈ M
  rw [mul_comm]
  exact hm d e x hx y hy

end QG.Approximation
