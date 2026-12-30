import QG.Recognition.Additivity

/-! From event projections to bounded Borel operators and the cyclic integral. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X A ι : Type} [MeasurableSpace X] {H : Hilbert}
    {μ : Measure X} {v w : H.E} {f g : X → ℂ} {F : TestsL2 X A} {R : Action F H}

abbrev Event (X : Type) [MeasurableSpace X] := {s : Set X // MeasurableSet s}

theorem indTotal (μ : Measure X) [IsFiniteMeasure μ] :
    Total (fun s : Event X => sqRep μ (ind s.val)) := by
  rw [totalSpan]
  let V := Submodule.span ℂ (Set.range fun s : Event X => sqRep μ (ind s.val))
  intro y
  change y ∈ closure (V : Set (Lp ℂ 2 μ))
  rw [← Submodule.topologicalClosure_coe]
  apply Lp.induction (by norm_num) (fun y => y ∈ V.topologicalClosure) _ _ V.isClosed_topologicalClosure
  · intro c s hs hm
    have hc : (Lp.simpleFunc.indicatorConst 2 hs hm.ne c : Lp ℂ 2 μ) =
        c • sqRep μ (ind s) := by
      rw [Lp.simpleFunc.coe_indicatorConst, ← sqSmul c (bbLp μ (indBB hs))]
      apply Lp.ext
      apply indicatorConstLp_coeFn.trans
      apply EventuallyEq.trans _ (sqCoe ((bbLp μ (indBB hs)).const_smul c)).symm
      exact ae_of_all _ fun x => by
        by_cases hx : x ∈ s <;> simp [hx, ind]
    rw [hc]
    exact V.le_topologicalClosure (V.smul_mem c (Submodule.subset_span
      (Set.mem_range_self (⟨s, hs⟩ : Event X))))
  · intro _ _ _ _ _ hx hy
    exact V.topologicalClosure.add_mem hx hy

def indicators (X : Type) [MeasurableSpace X] : TestsL2 X (Event X) where
  val s := ind s.val
  bb s := indBB s.property
  total := indTotal
  unit := ⟨_, MeasurableSet.univ⟩
  one := indUniv
  prod s t := ⟨_, s.property.inter t.property⟩
  mul s t := (mulInd s.val t.val).symm
  adj := id
  star_eq s := (starInd s.val).symm

namespace PVM

variable (B : PVM H X)

def action : Action (indicators X) H where
  U s := B.P s.val
  unit := B.unit
  mul s t := B.inter _ _ s.property t.property
  adj s := (ContinuousLinearMap.isSelfAdjoint_iff'.mp (B.symm s.val s.property)).symm

theorem repr (v : H.E) : Represents B.action v (B.law v) where
  finite := B.finite v
  diag s := by
    change ⟪v, B.P s.val v⟫_ℂ = ∫ x, ind s.val x ∂B.law v
    rw [B.expect s.property, indIntegral _ s.property, B.mass _ _ s.property]

def eval (f : X → ℂ) (v : H.E) : H.E := (B.repr v).vec f

theorem indicator {s : Set X} (hs : MeasurableSet s) (v : H.E) :
    B.eval (ind s) v = B.P s v := (B.repr v).test ⟨s, hs⟩

theorem evalPair (v w : H.E) (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    ⟪B.eval f v, B.eval g w⟫_ℂ = ⟪v, B.eval (star f * g) w⟫_ℂ :=
  (B.repr v).transfer (B.repr w) hf hg

theorem evalFlip (v w : H.E) (hf : IsBoundedBorel f) :
    ⟪B.eval f v, w⟫_ℂ = ⟪v, B.eval (star f) w⟫_ℂ := by
  simpa only [eval, (B.repr w).one, mul_one] using B.evalPair v w hf bbOne

theorem evalNorm {C : ℝ} (hc : 0 ≤ C) (hf : IsBoundedBorel f)
    (hb : ∀ x, ‖f x‖ ≤ C) (v : H.E) : ‖B.eval f v‖ ≤ C * ‖v‖ := by
  let := B.finite v
  suffices ‖B.eval f v‖ ≤ C * ‖B.eval 1 v‖ by
    simpa only [eval, (B.repr v).one] using this
  simp only [eval, Represents.vec, LinearIsometry.norm_map]
  apply sqBound (bbLp _ hf) (bbLp _ bbOne) le_rfl hc
  simpa only [Pi.one_apply, norm_one, mul_one] using hb

theorem boundedExists (f : X → ℂ) :
    ∃ T : Op H, IsBoundedBorel f → ∀ v, T v = B.eval f v := by
  by_cases hf : IsBoundedBorel f
  · let T : H.E →ₗ[ℂ] H.E := {
      toFun := B.eval f
      map_add' := by
        intro u v
        apply ext_inner_right ℂ
        intro w
        rw [B.evalFlip _ _ hf, inner_add_left, inner_add_left, B.evalFlip _ _ hf, B.evalFlip _ _ hf]
      map_smul' := by
        intro c v
        apply ext_inner_right ℂ
        intro w
        rw [B.evalFlip _ _ hf, inner_smul_left, inner_smul_left, B.evalFlip _ _ hf]
        rfl }
    obtain ⟨C, hc, hb⟩ := bbBound hf
    exact ⟨T.mkContinuous C (B.evalNorm hc hf hb), fun _ _ => rfl⟩
  exact ⟨0, fun h => (hf h).elim⟩

def bdd (f : X → ℂ) : Op H := (B.boundedExists f).choose

theorem bddEval (hf : IsBoundedBorel f) (v : H.E) : B.bdd f v = B.eval f v :=
  (B.boundedExists f).choose_spec hf v

theorem bddPair (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v w : H.E) :
    ⟪B.bdd f v, B.bdd g w⟫_ℂ = ⟪v, B.bdd (star f * g) w⟫_ℂ := by
  rw [B.bddEval hf, B.bddEval hg, B.bddEval (bbMul (bbStar hf) hg), B.evalPair _ _ hf hg]

theorem bddAdj (hf : IsBoundedBorel f) : (B.bdd f).adjoint = B.bdd (star f) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, B.bddEval hf, B.bddEval (bbStar hf), B.evalFlip _ _ hf]

theorem bddMul (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v : H.E) :
    B.bdd f (B.bdd g v) = B.bdd (f * g) v := by
  apply ext_inner_left ℂ
  intro w
  rw [← ContinuousLinearMap.adjoint_inner_left, B.bddAdj hf, B.bddPair (bbStar hf) hg, star_star]

theorem bddInd {s : Set X} (hs : MeasurableSet s) : B.bdd (ind s) = B.P s := by
  ext v
  rw [B.bddEval (indBB hs), B.indicator hs]

theorem bddNorm (hf : IsBoundedBorel f) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    ‖B.bdd f‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  rw [B.bddEval hf]
  exact B.evalNorm hc hf hb _

theorem bddDiag (hf : IsBoundedBorel f) (v : H.E) :
    ⟪v, B.bdd f v⟫_ℂ = ∫ x, f x ∂B.law v := by
  let := B.finite v
  rw [B.bddEval hf]
  exact (B.repr v).diagonal (bbLp _ hf)

end PVM

end QG.Recognition
