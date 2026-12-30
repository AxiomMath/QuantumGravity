import QG.Recognition.Maximal

/-! Self-adjointness by testing on the bounded bands. Agreement with the polarized
integral, maximal domains and full spectral structure. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X : Type} [MeasurableSpace X] {H : Hilbert} {f : X → ℂ}

omit [MeasurableSpace X] in
theorem selfCut (hf : star f = f) (n : ℕ) : star (cut f n) = cut f n := by
  ext x
  by_cases h : x ∈ band f n
  · simp only [Pi.star_apply, cut, Set.indicator_of_mem h]
    exact congrFun hf x
  simp [cut, h]

theorem polarPair {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v w x y : V) :
    ⟪v, y⟫_ℂ = (⟪v + w, x + y⟫_ℂ - ⟪v - w, x - y⟫_ℂ -
      Complex.I * (⟪v + Complex.I • w, x + Complex.I • y⟫_ℂ -
        ⟪v - Complex.I • w, x - Complex.I • y⟫_ℂ)) / 4 := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

namespace PVM

variable (B : PVM H X)

theorem flipCut (hm : Measurable f) (hr : star f = f) (n : ℕ) (v w : H.E) :
    ⟪B.bdd (cut f n) v, w⟫_ℂ = ⟪v, B.bdd (cut f n) w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, B.bddAdj (cutBB hm _), selfCut hr]

theorem symmetric (hm : Measurable f) (hr : star f = f) :
    (B.mult f).IsFormalAdjoint (B.mult f) := by
  intro v w
  have hl (a : (B.mult f).domain) :
      Tendsto (fun n => B.bdd (cut f n) a) atTop (𝓝 (B.mult f a)) :=
    B.limitIff.mp ⟨a.property, rfl⟩
  exact tendsto_nhds_unique (((hl v).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := (w : H.E)))).congr fun n => B.flipCut hm hr n _ _)
    (tendsto_const_nhds.inner (hl w))

theorem adjointValue (hm : Measurable f) (hr : star f = f)
    (v : (B.mult f).adjoint.domain) :
    Graph (B.mult f) v ((B.mult f).adjoint v) := by
  apply B.limitIff.mpr
  apply (B.bandLimit hm _).congr
  intro n
  apply ext_inner_right ℂ
  intro w
  have hw := B.bandGraph hm w n
  have he := LinearPMap.adjoint_isFormalAdjoint (B.dense hm) v
    ⟨B.P (band f n) w, hw.choose⟩
  rw [B.flip (bandMeas hm _), B.flipCut hm hr, ← hw.choose_spec]
  exact he

theorem selfAdjoint (hm : Measurable f) (hr : star f = f) : IsSelfAdjoint (B.mult f) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm (LinearPMap.le_of_le_graph ?_)
    (LinearPMap.IsFormalAdjoint.le_adjoint (B.dense hm) (B.symmetric hm hr))
  intro z hz
  obtain ⟨v, rfl⟩ := (LinearPMap.mem_graph_iff' _).mp hz
  exact graphMem.mp (B.adjointValue hm hr v)

theorem integral (hf : Measurable f) (v w : (B.mult f).domain) :
    ⟪(v : H.E), B.mult f w⟫_ℂ = polarized B.law f v w := by
  have hd (x : (B.mult f).domain) :
      (∫ p, f p ∂B.law x) = ⟪(x : H.E), B.mult f x⟫_ℂ := by
    rw [B.multEval hf]
    exact ((B.repr x).diagonal ((B.dom hf _).mp x.property)).symm
  unfold polarized
  rw [← Submodule.coe_add, ← Submodule.coe_sub, ← Submodule.coe_smul_of_tower,
    ← Submodule.coe_add, ← Submodule.coe_sub]
  rw [hd, hd, hd, hd]
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    LinearPMap.map_add, LinearPMap.map_sub, LinearPMap.map_smul]
  exact polarPair (v : H.E) (w : H.E) (B.mult f v) (B.mult f w)

def spectral : Spectral H X where
  P := B.P
  unit := B.unit
  symm := B.symm
  inter := B.inter
  add := B.add
  law := B.law
  finite := B.finite
  mass := B.mass
  mult := B.mult
  domain _ hf v := (B.dom hf v).trans (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable)
  integral _ hf := B.integral hf
  real f hf := B.selfAdjoint hf.complex_ofReal (by ext; simp)
  bounded := B.bdd
  agrees _ hf := B.agrees hf

end PVM

theorem canonicalMult (S : Spectral H X) (hf : Measurable f) :
    S.mult f = (fromSpectral S).mult f := by
  let B := fromSpectral S
  have hd (v : H.E) : v ∈ (S.mult f).domain ↔ v ∈ (B.mult f).domain :=
    (S.domain f hf v).trans (B.spectral.domain f hf v).symm
  refine LinearPMap.ext (Submodule.ext hd) ?_
  intro w hw hw'
  apply (B.dense hf).eq_of_inner_right ℂ
  intro v hv
  exact (S.integral f hf ⟨v, (hd v).mpr hv⟩ ⟨w, hw⟩).trans
    (B.integral hf ⟨v, hv⟩ ⟨w, hw'⟩).symm

theorem canonicalBounded (S : Spectral H X) (hf : IsBoundedBorel f) :
    S.bounded f = (fromSpectral S).bdd f := by
  have he := canonicalMult S hf.1
  rw [S.agrees _ hf, (fromSpectral S).agrees hf] at he
  ext v
  rw [← everywhereGraph, he, everywhereGraph]

end QG.Recognition
