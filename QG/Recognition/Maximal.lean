import QG.Recognition.SquareLimits

/-! The strong limit of bounded cuts is defined exactly on the second-moment domain. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {X : Type} [MeasurableSpace X] {v w : H.E} {f : X → ℂ}

theorem graphMem {T : PartialOp H} : Graph T v w ↔ (v, w) ∈ T.graph := by
  rw [LinearPMap.mem_graph_iff']
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨⟨v, h⟩, rfl⟩
  rintro ⟨⟨_, h⟩, he⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨h, rfl⟩

theorem graphExt {T U : PartialOp H} (he : ∀ v w, Graph T v w ↔ Graph U v w) : T = U := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨v, w⟩
  exact graphMem.symm.trans ((he v w).trans graphMem)

theorem everywhereGraph (T : Op H) : Graph (everywhere T) v w ↔ T v = w :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Submodule.mem_top, h⟩⟩

theorem graphValue {T : PartialOp H} (h : Graph T v w) (hv : v ∈ T.domain) : T ⟨v, hv⟩ = w :=
  h.choose_spec

def limitGraph (T : ℕ → Op H) : Submodule ℂ (H.E × H.E) where
  carrier := {p | Tendsto (fun n => T n p.1) atTop (𝓝 p.2)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    exact ha.add hb
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smul] at *
    exact ha.const_smul c

def PVM.mult (B : PVM H X) (f : X → ℂ) : PartialOp H :=
  (limitGraph (fun n => B.bdd (cut f n))).toLinearPMap

namespace PVM

variable (B : PVM H X)

theorem limitIff : Graph (B.mult f) v w ↔
    Tendsto (fun n => B.bdd (cut f n) v) atTop (𝓝 w) := by
  rw [graphMem, mult, Submodule.toLinearPMap_graph_eq]
  · rfl
  rintro ⟨x, y⟩ h (hx : x = 0)
  change Tendsto (fun n => B.bdd (cut f n) x) atTop (𝓝 y) at h
  subst x
  simp only [map_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem cutLimit (hf : Measurable f) (hv : MemLp f 2 (B.law v)) :
    Tendsto (fun n => B.bdd (cut f n) v) atTop (𝓝 (B.eval f v)) := by
  simp_rw [B.bddEval (cutBB hf _)]
  exact ((B.repr v).iso.continuous.tendsto _).comp (sqCut hf hv)

theorem graphIff (hf : Measurable f) :
    Graph (B.mult f) v w ↔ MemLp f 2 (B.law v) ∧ B.eval f v = w := by
  rw [B.limitIff]
  constructor
  · intro hl
    let := B.finite v
    have hm : MemLp f 2 (B.law v) := by
      apply sqFatou (l := atTop) (u := cut f) (fun n => bbLp _ (cutBB hf n)) hf _
        (C := ‖w‖ ^ 2 + 1)
      · have hb := (hl.norm.pow 2).eventually_lt_const
          (show ‖w‖ ^ 2 < ‖w‖ ^ 2 + 1 by linarith)
        simp only [B.bddEval (cutBB hf _), eval, Represents.vec, LinearIsometry.norm_map] at hb
        exact (hb.mono fun _ h => h.le).frequently
      · exact sqTendstoOfEq (ae_of_all _ fun x => (bandMem f x).mono fun _ hx =>
          (Set.indicator_of_mem hx f).symm)
    exact ⟨hm, tendsto_nhds_unique (B.cutLimit hf hm) hl⟩
  rintro ⟨hv, rfl⟩
  exact B.cutLimit hf hv

theorem dom (hf : Measurable f) (v : H.E) :
    v ∈ (B.mult f).domain ↔ MemLp f 2 (B.law v) := by
  constructor
  · intro hv
    exact ((B.graphIff hf).mp (show Graph (B.mult f) v (B.mult f ⟨v, hv⟩) from ⟨hv, rfl⟩)).1
  intro hv
  exact ((B.graphIff hf).mpr ⟨hv, rfl⟩).choose

theorem agrees (hf : IsBoundedBorel f) : B.mult f = everywhere (B.bdd f) := by
  apply graphExt
  intro v w
  let := B.finite v
  rw [B.graphIff hf.1, everywhereGraph, B.bddEval hf, and_iff_right (bbLp _ hf)]

theorem multEval (hf : Measurable f) (v : (B.mult f).domain) :
    B.mult f v = B.eval f v :=
  ((B.graphIff hf).mp (show Graph (B.mult f) v (B.mult f v) from ⟨v.property, rfl⟩)).2.symm

theorem bandLimit (hf : Measurable f) (v : H.E) :
    Tendsto (fun n => B.P (band f n) v) atTop (𝓝 v) := by
  let := B.finite v
  have hl := ((B.repr v).iso.continuous.tendsto _).comp (sqCut hf (bbLp (B.law v) bbOne))
  change Tendsto (fun n => B.eval (ind (band f n)) v) atTop (𝓝 ((B.repr v).vec 1)) at hl
  simp only [B.indicator (bandMeas hf _), (B.repr v).one] at hl
  exact hl

theorem bandGraph (hf : Measurable f) (v : H.E) (n : ℕ) :
    Graph (B.mult f) (B.P (band f n) v) (B.bdd (cut f n) v) := by
  rw [B.limitIff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← B.bddInd (bandMeas hf n), B.bddMul (cutBB hf m) (indBB (bandMeas hf n))]
  have he : cut f m * ind (band f n) = cut f n := by
    ext x
    by_cases h : x ∈ band f n
    · have h' : x ∈ band f m := (show ‖f x‖ ≤ (n : ℝ) from h).trans (Nat.cast_le.mpr hm)
      simp [cut, ind, h, h']
    simp [cut, ind, h]
  rw [he]

theorem dense (hf : Measurable f) : Dense ((B.mult f).domain : Set H.E) :=
  fun v => mem_closure_of_tendsto (B.bandLimit hf v)
    (Eventually.of_forall fun n => (B.bandGraph hf v n).choose)

end PVM

end QG.Recognition
