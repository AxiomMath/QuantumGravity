import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordEquation
import QG.Scalar.Geometry.Dirichlet.StrongProduct

/-! Spatial Leibniz estimates near a point of the original Newton chart. -/

noncomputable section
open Filter Set QG.ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem spatialWord_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set Space3} {f : Space3 → E} (hO : IsOpen O) (w : List Axis) (n : ℕ)
    (hf : ContDiffOn ℝ (↑(n + w.length) : ℕ∞ω) f O) :
    ContDiffOn ℝ n (spatialDifferentialWord f w) O := by
  induction w generalizing n with
  | nil => simpa only [List.length_nil, add_zero, spatialDifferentialWord_nil] using hf
  | cons i w ih =>
    have h : ContDiffOn ℝ (↑(n+1) : ℕ∞ω) (spatialDifferentialWord f w) O :=
      ih (n+1) (by rwa [show n+1+w.length = n+(i::w).length by simp only [List.length_cons]; omega])
    exact (h.fderiv_of_isOpen hO (m := n) (by norm_cast)).clm_apply contDiffOn_const

private theorem partialD_eq_of_germ {f g : Function3} {x : Space3} (h : f =ᶠ[𝓝 x] g) (i : Axis) :
    partialD f i x = partialD g i x := congrFun (congrArg DFunLike.coe h.fderiv_eq) (axis i)

theorem entranceSpatialWord_ofFn_eq_iteratedFDeriv {n : ℕ} {O : Set Space3}
    {f : Function3} (hO : IsOpen O) (hf : ContDiffOn ℝ n f O) (w : Fin n → Axis)
    {x : Space3} (hx : x ∈ O) : spatialDifferentialWord f (List.ofFn w) x =
      iteratedFDeriv ℝ n f x (axis ∘ w) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, spatialDifferentialWord_cons]
    have hLow : ContDiffOn ℝ n f O := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have he : spatialDifferentialWord f (List.ofFn (fun i => w i.succ)) =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ n f y (fun i => axis (w i.succ)) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ O from hO.mem_nhds hx).mono fun y hy =>
        ih hLow (fun i => w i.succ) hy
    change partialD (spatialDifferentialWord f (List.ofFn (fun i => w i.succ))) (w 0) x = _
    rw [partialD_eq_of_germ he]
    have hAt := hf.contDiffAt (hO.mem_nhds hx)
    have hDerivative := hAt.differentiableAt_iteratedFDeriv (m := n) (by
      exact_mod_cast Nat.lt_succ_self n)
    simpa only [partialD, Function.comp_apply, Fin.tail_def] using
      (hDerivative.iteratedFDeriv_succ_apply_left' (m := axis ∘ w)).symm

theorem entranceSpatialWord_norm_le_iteratedFDeriv {O : Set Space3} {f : Function3}
    (hO : IsOpen O) (w : List Axis) (hf : ContDiffOn ℝ (w.length : ℕ∞ω) f O)
    {x : Space3} (hx : x ∈ O) :
    ‖spatialDifferentialWord f w x‖ ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  nth_rw 1 [← List.ofFn_get w]
  rw [entranceSpatialWord_ofFn_eq_iteratedFDeriv hO hf _ hx]
  simpa only [Function.comp_apply, axis, EuclideanSpace.single, PiLp.norm_single, norm_one,
    Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ w.length f x).le_opNorm (axis ∘ w.get)

private theorem partialD_list_sum_at {α : Type*} (l : List α) (F : α → Function3)
    {x : Space3} (hF : ∀ j ∈ l, DifferentiableAt ℝ (F j) x) (i : Axis) :
    partialD (fun y => (l.map (fun j => F j y)).sum) i x =
      (l.map (fun j => partialD (F j) i x)).sum := by
  simp_rw [sum_map_eq_finset]
  exact partialD_sum _ (f := fun j : Fin l.length => F l[j])
    (fun j _ => hF l[j] (List.getElem_mem _)) i

/-- Leibniz on the actual open coefficient chart, with each term indexed
by its ordered selection and retaining multiplicity. -/
theorem entranceSpatial_product {O : Set Space3} {f g : Function3}
    (hO : IsOpen O) (w : List Axis) (hf : ContDiffOn ℝ (w.length : ℕ∞ω) f O)
    (hg : ContDiffOn ℝ (w.length : ℕ∞ω) g O) (x : Space3) (hx : x ∈ O) :
    spatialDifferentialWord (fun y => f y * g y) w x =
      ((productLists w).map (fun p => spatialDifferentialWord f p.1 x *
        spatialDifferentialWord g p.2 x)).sum := by
  induction w generalizing x with
  | nil => simp [productLists, spatialDerivative]
  | cons i w ih =>
    have hf₀ : ContDiffOn ℝ (w.length : ℕ∞ω) f O :=
      hf.of_le (by exact_mod_cast Nat.le_succ w.length)
    have hg₀ : ContDiffOn ℝ (w.length : ℕ∞ω) g O :=
      hg.of_le (by exact_mod_cast Nat.le_succ w.length)
    have hGerm : spatialDifferentialWord (fun y => f y * g y) w =ᶠ[𝓝 x]
        fun y => ((productLists w).map (fun p => spatialDifferentialWord f p.1 y *
          spatialDifferentialWord g p.2 y)).sum :=
      (show ∀ᶠ y in 𝓝 x, y ∈ O from hO.mem_nhds hx).mono fun y hy => ih hf₀ hg₀ y hy
    have hF (p : List Axis × List Axis) (hp : p ∈ productLists w) :
        DifferentiableAt ℝ (spatialDifferentialWord f p.1) x := by
      have hl := (productLists_spec hp).1.length_le
      exact ((spatialWord_contDiffOn hO p.1 1
        (hf.of_le (by exact_mod_cast (show 1+p.1.length ≤ (i::w).length by
          simp only [List.length_cons]; omega)))).contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
    have hG (p : List Axis × List Axis) (hp : p ∈ productLists w) :
        DifferentiableAt ℝ (spatialDifferentialWord g p.2) x := by
      have hl := (productLists_spec hp).2.1.length_le
      exact ((spatialWord_contDiffOn hO p.2 1
        (hg.of_le (by exact_mod_cast (show 1+p.2.length ≤ (i::w).length by
          simp only [List.length_cons]; omega)))).contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
    change partialD (spatialDifferentialWord (fun y => f y * g y) w) i x = _
    rw [partialD_eq_of_germ hGerm,
      partialD_list_sum_at _ (fun p y => spatialDifferentialWord f p.1 y *
        spatialDifferentialWord g p.2 y) (fun p hp => (hF p hp).mul (hG p hp))]
    simp only [productLists, List.map_append, List.sum_append, List.map_map, Function.comp_apply,
      ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [partialD_mul (hF p hp) (hG p hp)]
    change _ = partialD (spatialDifferentialWord f p.1) i x * spatialDifferentialWord g p.2 x +
      spatialDifferentialWord f p.1 x * partialD (spatialDifferentialWord g p.2) i x
    ring

private theorem productLists_sum_empty_left (w : List Axis) (F : (List Axis × List Axis) → ℝ) :
    ((productLists w).map (fun p => if p.1 = [] then F p else 0)).sum = F ([],w) := by
  induction w generalizing F with
  | nil => simp [productLists]
  | cons i w ih =>
    simpa [productLists, Function.comp_def] using ih (fun p => F (p.1,i::p.2))

/-- The undifferentiated coefficient is used exactly once on the whole
rate word. In every other term at most a proper-length rate word occurs. -/
theorem entranceSpatial_product_principal_bound {O : Set Space3} {f g : Function3}
    (hO : IsOpen O) (w : List Axis) (hf : ContDiffOn ℝ (w.length : ℕ∞ω) f O)
    (hg : ContDiffOn ℝ (w.length : ℕ∞ω) g O) (x : Space3) (hx : x ∈ O)
    {P : ℝ} (hP : 0 ≤ P)
    (h : ∀ p ∈ productLists w, p.1 ≠ [] →
      ‖spatialDifferentialWord f p.1 x * spatialDifferentialWord g p.2 x‖ ≤ P) :
    ‖spatialDifferentialWord (fun y => f y * g y) w x‖ ≤
      ‖f x‖ * ‖spatialDifferentialWord g w x‖ + (2 : ℝ) ^ w.length * P := by
  let F := fun p : List Axis × List Axis =>
    spatialDifferentialWord f p.1 x * spatialDifferentialWord g p.2 x
  let A := fun p : List Axis × List Axis => if p.1 = [] then F p else 0
  let R := fun p : List Axis × List Axis => if p.1 = [] then 0 else F p
  have hF : F = fun p => A p + R p := by
    funext p
    by_cases hp : p.1 = [] <;> simp [A,R,hp]
  have hA : ((productLists w).map A).sum = f x * spatialDifferentialWord g w x :=
    productLists_sum_empty_left w F
  rw [entranceSpatial_product hO w hf hg x hx, show
    ((productLists w).map (fun p => spatialDifferentialWord f p.1 x *
      spatialDifferentialWord g p.2 x)).sum = ((productLists w).map F).sum from rfl,
    hF, List.sum_map_add, hA]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  apply add_le_add_right
  rw [sum_map_eq_finset]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => P) fun i _ => ?_).trans_eq ?_)
  · change ‖R (productLists w)[i.val]‖ ≤ P
    unfold R
    split_ifs with hi
    · simpa using hP
    · exact h (productLists w)[i.val] (List.getElem_mem _) hi
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, productLists_length]
    norm_cast

end QG.Scalar.Geometry.AuxiliaryPrice
