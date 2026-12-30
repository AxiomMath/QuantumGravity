import QG.Geometry.Hamiltonian.LabelGenerator
import QG.Geometry.Hamiltonian.WeightedSplit

/-! Differentiate the free data and both potentials in the weighted
spaces before taking their pointwise representatives. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

def freeDirection (c : Constants) (v : Fields) (x : Space3) : Direction where
  metric := c.kappa • (Matrix.of fun i j => v.q i j x)
  momentum := c.kappa⁻¹ • (Matrix.of fun i j => v.p i j x)
  phi := v.phi x
  pi := v.pi x

def labelDirection (c : Constants) (v : Label) := freeDirection c (fields v)

variable {s : ℕ} {a : ℝ → FreeData s} {v : FreeData s} {P : ℝ → Unknown s} {w : Unknown s}

private theorem longitudinal_deriv (hp : HasDerivAt P w 0) (i j : Axis) (x : Space3) :
    HasDerivAt (fun t => longitudinal (readPotential (P t)).Y i j x)
      (longitudinal (readPotential w).Y i j x) 0 := by
  let L : Unknown s →L[ℝ] ℝ := sobEval (s+1) 1 x ∘L
    (ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i) ∘L
      sobLongitudinal s ∘L ContinuousLinearMap.snd ℝ _ _
  have hL (u : Unknown s) : L u = longitudinal (readPotential u).Y i j x :=
    congrFun (sobLongitudinal_value u.2 i j) x
  have h := L.hasFDerivAt.comp_hasDerivAt 0 hp
  simp only [Function.comp_def, hL] at h
  exact h

private theorem momentum_deriv (c : Constants) (ha : HasDerivAt a v 0)
    (hp : HasDerivAt P w 0) (i j : Axis) (x : Space3) :
    HasDerivAt (fun t => (readData (a t)).momentum c (readPotential (P t)) x i j)
      (c.kappa⁻¹ * (readData v).p i j x + longitudinal (readPotential w).Y i j x) 0 := by
  let L : FreeData s →L[ℝ] ℝ := sobEval (s+1) 1 x ∘L ContinuousLinearMap.proj j ∘L
    ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
  have h : HasDerivAt (fun t => (readData (a t)).p i j x) ((readData v).p i j x) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 ha
  apply ((h.const_mul c.kappa⁻¹).fun_add (longitudinal_deriv hp i j x)).congr_of_eventuallyEq
  refine .of_forall fun t => ?_
  simp only [Fields.momentum, Matrix.of_apply, longitudinal, divergence, div_eq_mul_inv]
  ring

private theorem metric_deriv (c : Constants) (ha : HasDerivAt a v 0)
    (hp : HasDerivAt P w 0) (i j : Axis) (x : Space3) :
    HasDerivAt (fun t => (readData (a t)).metric c (readPotential (P t)) x i j)
      ((readPotential w).u x * kr i j + c.kappa * (readData v).q i j x) 0 := by
  let F : FreeData s →L[ℝ] ℝ := sobEval (s+2) 0 x ∘L ContinuousLinearMap.proj j ∘L
    ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _
  let G : Unknown s →L[ℝ] ℝ := sobEval (s+2) 0 x ∘L ContinuousLinearMap.fst ℝ _ _
  have hq : HasDerivAt (fun t => (readData (a t)).q i j x) ((readData v).q i j x) 0 :=
    F.hasFDerivAt.comp_hasDerivAt 0 ha
  have hu : HasDerivAt (fun t => (readPotential (P t)).u x) ((readPotential w).u x) 0 :=
    G.hasFDerivAt.comp_hasDerivAt 0 hp
  exact ((hu.const_add 1).mul_const _).add (hq.const_mul _)

theorem data_direction (c : Constants) (ha : HasDerivAt a v 0) (hp : HasDerivAt P w 0)
    (x : Space3) :
    let d := direction c (readData ∘ a) (readPotential ∘ P) x
    let e := freeDirection c (readData v) x
    let u := readPotential w
    d.metric = e.metric + u.u x • (1 : Mat3) ∧
    d.momentum = e.momentum + longitudinalAt u.Y x ∧ d.phi = e.phi ∧ d.pi = e.pi := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    exact (metric_deriv c ha hp i j x).deriv.trans (add_comm _ _)
  · ext i j
    exact (momentum_deriv c ha hp i j x).deriv
  · let L : FreeData s →L[ℝ] ℝ := sobEval (s+2) 0 x ∘L
      ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _
    exact (L.hasFDerivAt.comp_hasDerivAt 0 ha).deriv
  · let L : FreeData s →L[ℝ] ℝ := sobEval (s+1) 1 x ∘L
      ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
    exact (L.hasFDerivAt.comp_hasDerivAt 0 ha).deriv

end QG.Geometry.Hamiltonian
