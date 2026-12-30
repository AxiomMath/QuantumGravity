import QG.Approximation.Symbols.Moments

/-! The directional polynomials contain the constant coordinate and every angular
coordinate of each shape. The boxes may be chosen independently. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

def shapeCoordinate (b i : ℕ) : C(Shape b,ℝ) :=
  ⟨fun θ => (1/2 : ℝ)^i * (θ i).val,by fun_prop⟩

theorem summable_coordinate (b : ℕ) :
    Summable fun i => ‖shapeCoordinate b i‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_right (b:ℝ))
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  change ‖(1/2:ℝ)^i * (θ i).val‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (θ i).property) (by positivity)

theorem separate_shape (b : ℕ) (θ η : Shape b) (h : θ ≠ η) :
    ∃ i, shapeCoordinate b i θ ≠ shapeCoordinate b i η := by
  by_contra! hn
  apply h
  ext i
  exact mul_left_cancel₀ (show (1/2:ℝ)^i ≠ 0 by positivity) (hn i)

def angle (D : ShapeFlow) (n : Space3) := ⟪n,D.pole⟫_ℝ ^ 2

theorem angle_range (D : ShapeFlow) {n : Space3} (hn : ‖n‖ = 1) : angle D n ∈ Icc 0 1 := by
  have he := abs_real_inner_le_norm n D.pole
  rw [hn,D.unit,mul_one] at he
  exact ⟨sq_nonneg _,by rw [angle,← sq_abs]; exact pow_le_one₀ (abs_nonneg _) he⟩

def logShift (D : ShapeFlow) (θ : ShapeData) (n : Space3) := θ 0 + speed D θ n

def directional (D : ShapeFlow) (b : ℕ) : ℝ → C(Shape b,ℝ) :=
  laplace (extendedFrequency D) (shapeCoordinate b)

theorem laplace_coordinate {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {v : ℕ → C(X,ℝ)} (D : ShapeFlow) (hv : Summable fun i => ‖v i‖)
    {x : ℝ} (hx : x ∈ Icc 0 1) (y : X) :
    laplace (extendedFrequency D) v x y = v 0 y +
      ∑' j, Real.exp (D.freq j * x) * v (j+1) y := by
  have h := (laplace_bound (extended_range D) hv hx).of_norm
  have ht : Summable fun j => Real.exp (extendedFrequency D (j+1) * x) • v (j+1) :=
    (summable_nat_add_iff 1).mpr h
  rw [laplace,h.tsum_eq_zero_add,ContinuousMap.add_apply,← ContinuousMap.tsum_apply ht]
  simp only [extendedFrequency,zero_mul,Real.exp_zero,one_smul,ContinuousMap.smul_apply,smul_eq_mul]

theorem directional_value (D : ShapeFlow) {b : ℕ} (θ : Shape b)
    {n : Space3} (hn : ‖n‖ = 1) :
    directional D b (angle D n) θ = logShift D (parameter θ).val n := by
  rw [directional,laplace_coordinate D (summable_coordinate b) (angle_range D hn),logShift,speed]
  apply congrArg₂ (· + ·)
  · simp [shapeCoordinate,parameter]
  apply tsum_congr
  intro j
  simp only [shapeCoordinate,
    ContinuousMap.coe_mk,angularTerm,parameter,angle,zpow_sub₀
      (by norm_num : (2 : ℝ) ≠ 0),zpow_one,zpow_neg,zpow_natCast,← inv_pow,pow_succ]
  ring

theorem directional_total {b : ℕ} (D : ShapeFlow) {s : Set ℝ}
    (hs : s ⊆ Ioo 0 1) (ho : IsOpen s) (hn : s.Nonempty)
    {M : Submodule ℝ C(Shape b,ℝ)} (hc : IsClosed (M : Set C(Shape b,ℝ)))
    (hm : ∀ d : ℕ, ∀ x ∈ s, directional D b x ^ d ∈ M)
    (z : C(Shape b,ℝ)) : z ∈ M :=
  laplace_total D hs ho hn hc (summable_coordinate b) (separate_shape b) hm z

theorem directional_dense {b : ℕ} (D : ShapeFlow) {s : Set ℝ}
    (hs : s ⊆ Ioo 0 1) (ho : IsOpen s) (hn : s.Nonempty) :
    Dense (Submodule.span ℝ {f : C(Shape b,ℝ) |
      ∃ d : ℕ, ∃ x ∈ s, f = directional D b x ^ d} : Set C(Shape b,ℝ)) := by
  let M := Submodule.span ℝ {f : C(Shape b,ℝ) | ∃ d : ℕ, ∃ x ∈ s, f = directional D b x ^ d}
  exact directional_total D hs ho hn M.isClosed_topologicalClosure fun d x hx =>
    M.le_topologicalClosure (Submodule.subset_span ⟨d,x,hx,rfl⟩)

end QG.Approximation
