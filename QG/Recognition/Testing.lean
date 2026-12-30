import QG.Recognition.Square

/-! A generating family of bounded functions and its cyclic isometries. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

open Finsupp

variable {X A : Type} [MeasurableSpace X] {H : Hilbert}
    {μ ν : Measure X} {v w : H.E} {f g : X → ℂ}

structure TestsL2 (X A : Type) [MeasurableSpace X] where
  val : A → X → ℂ
  bb : ∀ a, IsBoundedBorel (val a)
  total : ∀ (μ : Measure X) [IsFiniteMeasure μ], Total (fun a => sqRep μ (val a))
  unit : A
  one : val unit = 1
  prod : A → A → A
  mul : ∀ a b, val (prod a b) = val a * val b
  adj : A → A
  star_eq : ∀ a, val (adj a) = star (val a)

variable {F : TestsL2 X A}

structure Action (F : TestsL2 X A) (H : Hilbert) where
  U : A → Op H
  unit : U F.unit = 1
  mul : ∀ a b, U (F.prod a b) = U a * U b
  adj : ∀ a, U (F.adj a) = (U a).adjoint

structure Represents (R : Action F H) (v : H.E) (μ : Measure X) : Prop where
  finite : IsFiniteMeasure μ
  diag : ∀ a, ⟪v, R.U a v⟫_ℂ = ∫ x, F.val a x ∂μ

theorem TestsL2.induction (F : TestsL2 X A) (μ : Measure X) [IsFiniteMeasure μ]
    (P : (X → ℂ) → Prop) (ht : ∀ a, P (F.val a)) (hz : P 0)
    (ha : ∀ f g, IsBoundedBorel f → IsBoundedBorel g → P f → P g → P (f + g))
    (hs : ∀ (c : ℂ) f, IsBoundedBorel f → P f → P (c • f))
    (hc : ∀ u : ℕ → X → ℂ, (∀ n, IsBoundedBorel (u n)) → (∀ n, P (u n)) →
      Tendsto (fun n => sqRep μ (u n)) atTop (𝓝 (sqRep μ f)) → P f) : P f := by
  let V : Submodule ℂ (Lp ℂ 2 μ) := {
    carrier := {y | ∃ g, IsBoundedBorel g ∧ P g ∧ sqRep μ g = y}
    zero_mem' := ⟨0, bbConst 0, hz, sqZero μ⟩
    add_mem' := by
      rintro _ _ ⟨a, ba, pa, rfl⟩ ⟨b, bb, pb, rfl⟩
      exact ⟨_, bbAdd ba bb, ha a b ba bb pa pb, sqAdd (bbLp μ ba) (bbLp μ bb)⟩
    smul_mem' := by
      rintro c _ ⟨a, ba, pa, rfl⟩
      exact ⟨_, bbSmul c ba, hs c _ ba pa, sqSmul c (bbLp μ ba)⟩ }
  have hd : Dense (V : Set (Lp ℂ 2 μ)) := by
    apply ((totalSpan _).mp (F.total μ)).mono
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨F.val a, F.bb a, ht a, rfl⟩
  obtain ⟨y, hy, hl⟩ := mem_closure_iff_seq_limit.mp (hd (sqRep μ f))
  change ∀ n, ∃ g, IsBoundedBorel g ∧ P g ∧ sqRep μ g = y n at hy
  choose u bu pu hu using hy
  exact hc u bu pu ((funext hu).symm ▸ hl)

theorem sqTendsto {u : ℕ → X → ℂ} {g' : ℕ → X → ℂ}
    (hμ : μ ≤ ν) (hu : ∀ n, MemLp (u n) 2 ν) (hf : MemLp f 2 ν)
    (hg' : ∀ n, MemLp (g' n) 2 μ) (hg : MemLp g 2 μ)
    (hl : Tendsto (fun n => sqRep ν (u n)) atTop (𝓝 (sqRep ν f)))
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ n x, ‖g' n x - g x‖ ≤ C * ‖u n x - f x‖) :
    Tendsto (fun n => sqRep μ (g' n)) atTop (𝓝 (sqRep μ g)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hl ⊢
  simp only [dist_eq_norm, ← sqSub (hg' _) hg, ← sqSub (hu _) hf] at hl ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    sqBound ((hg' n).sub hg) ((hu n).sub hf) hμ hc (h n)) (by simpa using hl.const_mul C)

variable {R : Action F H}

theorem Represents.gram (h : Represents R v μ) :
    Matrix.gram ℂ (fun a => R.U a v) = Matrix.gram ℂ (fun a => sqRep μ (F.val a)) := by
  let := h.finite
  ext a b
  rw [Matrix.gram_apply, Matrix.gram_apply, ← ContinuousLinearMap.adjoint_inner_right,
    ← R.adj]
  change ⟪v, (R.U (F.adj a) * R.U b) v⟫_ℂ = _
  rw [← R.mul, h.diag, F.mul, F.star_eq,
    sqInner (bbLp _ (F.bb a)) (bbLp _ (F.bb b))]
  rfl

def Represents.iso (h : Represents R v μ) : Lp ℂ 2 μ →ₗᵢ[ℂ] H.E :=
  let := h.finite
  (linearCombination ℂ fun a => R.U a v).extendOfIsometry (F.total μ)
    (Registration.combination_norm h.gram)

def Represents.vec (h : Represents R v μ) (f : X → ℂ) : H.E := h.iso (sqRep μ f)

theorem Represents.test (h : Represents R v μ) (a : A) : h.vec (F.val a) = R.U a v := by
  let := h.finite
  have he := LinearMap.extendOfIsometry_eq (linearCombination ℂ fun a => R.U a v)
    (F.total μ) (Registration.combination_norm h.gram) (single a 1)
  simp only [linearCombination_single, one_smul] at he
  exact he

theorem Represents.one (h : Represents R v μ) : h.vec 1 = v := by
  rw [← F.one, h.test, R.unit, one_apply_eq_self]

theorem Represents.add (h : Represents R v μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    h.vec (f + g) = h.vec f + h.vec g := by rw [vec, sqAdd hf hg, map_add]; rfl

theorem Represents.smul (h : Represents R v μ) (c : ℂ) (hf : MemLp f 2 μ) :
    h.vec (c • f) = c • h.vec f := by rw [vec, sqSmul c hf, map_smul]; rfl

theorem Represents.norm (h : Represents R v μ) (hf : MemLp f 2 μ) :
    ‖h.vec f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by rw [vec, LinearIsometry.norm_map, sqNorm hf]

theorem Represents.diagonal (h : Represents R v μ) (hf : MemLp f 2 μ) :
    ⟪v, h.vec f⟫_ℂ = ∫ x, f x ∂μ := by
  let := h.finite
  conv_lhs => lhs; rw [← h.one]
  rw [vec, vec, LinearIsometry.inner_map_map, sqInner (bbLp μ bbOne) hf]
  simp

end QG.Recognition
