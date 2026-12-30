import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterCore
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantNumberBudget

/-! Complementary ordinary Weyl columns generate the amplified coherent graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private screenExp_analytic_line frequently_real_approach screenExp_continuous from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private enclosureFourthWeight_measurable from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantNumberBudget
open private expQuarter_graph_of_half from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody

variable {H : Hilbert} {hbar : ℝ}

def amplifiedWeight (k : ℝ) : ℝ := Real.sqrt 3 * max 1 (Real.exp (k/4))

theorem amplifiedWeight_measurable : Measurable amplifiedWeight := by
  unfold amplifiedWeight
  fun_prop

theorem amplifiedWeight_ge_one (k : ℝ) : 1 ≤ amplifiedWeight k := by
  have h : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  exact (by rw [← mul_one (1 : ℝ)]; exact mul_le_mul h (le_max_left _ _) zero_le_one (Real.sqrt_nonneg _))

theorem amplifiedWeight_eq :
    (fun k => (amplifiedWeight k : ℂ)) = (Real.sqrt 3 : ℂ) • enclosureFourthWeight := by
  funext k
  simp only [amplifiedWeight, enclosureFourthWeight, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

/-- The algebraic span of the coherent and weighted coherent columns
from the fixed real symplectic complement. -/
def realWeightedSpan (F : Fock H hbar) (A : PartialOp areaEnclosureScreenHilbert)
    (S : Submodule ℝ dialScreen) : Submodule ℂ (H.E × H.E) :=
  Submodule.span ℂ {p | ∃ a ∈ S, ∃ b, Graph A a b ∧ p = (screenExp F a,screenExp F b)}

private abbrev Pair (H : Hilbert) := WithLp 2 (H.E × H.E)

private theorem analytic_pairs_mem (F : Fock H hbar) (V : Submodule ℂ (H.E × H.E))
    (hV : IsClosed (V : Set (H.E × H.E))) (a b c d : dialScreen)
    (hReal : ∀ r : ℝ, (screenExp F (a + (r : ℂ) • b),
      screenExp F (c + (r : ℂ) • d)) ∈ V) (z : ℂ) :
    (screenExp F (a + z • b),screenExp F (c + z • d)) ∈ V := by
  let E := WithLp.prodContinuousLinearEquiv 2 ℂ H.E H.E
  let U := V.comap E.toLinearMap
  have hU : IsClosed (U : Set (Pair H)) := hV.preimage E.continuous
  let : CompleteSpace U := hU.completeSpace_coe
  let p (w : ℂ) : Pair H := WithLp.toLp 2 (screenExp F (a + w • b),screenExp F (c + w • d))
  change p z ∈ U
  rw [← U.orthogonal_orthogonal]
  refine (Uᗮ.mem_orthogonal' _).mpr fun y hy => ?_
  let f (w : ℂ) : ℂ := ⟪y.fst,screenExp F (a + w • b)⟫_ℂ + ⟪y.snd,screenExp F (c + w • d)⟫_ℂ
  have hf : AnalyticOnNhd ℂ f univ := by
    intro w hw
    exact (((innerSL ℂ y.fst).analyticAt _).comp (screenExp_analytic_line F a b w hw)).add
      (((innerSL ℂ y.snd).analyticAt _).comp (screenExp_analytic_line F c d w hw))
  have hz : f z = 0 := by
    refine hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ (0 : ℂ)) ?_ (mem_univ z)
    apply frequently_real_approach.mono
    rintro _ ⟨r,rfl⟩
    have hr : p (r : ℂ) ∈ U := hReal r
    exact (U.mem_orthogonal' _).mp hy _ hr
  rw [← inner_conj_symm]
  change conj (f z) = 0
  rw [hz, map_zero]

private theorem realWeightedSpan_complexDomain (F : Fock H hbar)
    (A : PartialOp areaEnclosureScreenHilbert) (S : Submodule ℝ dialScreen)
    (hDom : ∀ a ∈ S, a ∈ A.domain)
    {a b : dialScreen} (hb : Graph A a b)
    (ha : ∃ u ∈ S, ∃ v ∈ S, a = u + Complex.I • v) :
    (screenExp F a,screenExp F b) ∈ (realWeightedSpan F A S).topologicalClosure := by
  obtain ⟨u,hu,v,hv,rfl⟩ := ha
  obtain ⟨r,hr⟩ := graphExists.mp (hDom u hu)
  obtain ⟨s,hs⟩ := graphExists.mp (hDom v hv)
  have hAdd (z : ℂ) : Graph A (u + z • v) (r + z • s) :=
    graphMem.mpr (A.graph.add_mem (graphMem.mp hr) (A.graph.smul_mem z (graphMem.mp hs)))
  rw [graphUnique hb (hAdd Complex.I)]
  apply analytic_pairs_mem F (realWeightedSpan F A S).topologicalClosure
    (Submodule.isClosed_topologicalClosure _) u v r s _ Complex.I
  intro t
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  exact ⟨u + (t : ℂ) • v, S.add_mem hu (S.smul_mem t hv),r+(t : ℂ) • s,hAdd _,rfl⟩

/-- The inverse half-power domain is contained in the amplified weight domain. -/
theorem amplifiedWeight_domain_of_half (KR : Spectrum areaEnclosureScreenHilbert)
    {a b : dialScreen} (h : Graph (KR.mult (enclosureExpSymbol (1/2))) a b) :
    a ∈ (KR.mult (fun k => (amplifiedWeight k : ℂ))).domain := by
  obtain ⟨q,hq,_⟩ := expQuarter_graph_of_half KR h
  obtain ⟨r,hr⟩ := graphExists.mp (enclosureFourthWeight_domain KR hq)
  apply graphExists.mpr
  rw [amplifiedWeight_eq]
  exact ⟨_,graphSmul enclosureFourthWeight_measurable hr (Real.sqrt 3 : ℂ)⟩

/-- The real complementary labels give the entire amplified weighted
graph after taking the closed complex span of their vacuum pairs. -/
theorem amplifiedWeight_real_graph_core (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (S : ClosedSubmodule ℝ dialScreen)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hHalf : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.symplComp.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (1/2))) v (J.symm a)) :
    let A := KR.mult (fun k => (amplifiedWeight k : ℂ))
    coherentWeightGraph F A =
      ((realWeightedSpan F A S.symplComp.toSubmodule).topologicalClosure :
        Set (H.E × H.E)) := by
  intro A
  let V := (realWeightedSpan F A S.symplComp.toSubmodule).topologicalClosure
  have hDom (a : dialScreen) (ha : a ∈ S.symplComp.toSubmodule) : a ∈ A.domain := by
    have hFix : (a,a) ∈ tomitaGraph S.symplComp.toSubmodule :=
      ⟨a,ha,0,S.symplComp.zero_mem,by simp,by simp⟩
    exact amplifiedWeight_domain_of_half KR ((hHalf a a).mp hFix)
  refine le_antisymm ?_ ?_
  · apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,h,rfl⟩
    have hA : Measurable (fun k => (amplifiedWeight k : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp amplifiedWeight_measurable
    have hCore := domainCore KR (enclosureExpSymbol_measurable (1/2)) hA
    obtain ⟨x,y,hxy,hx,hy⟩ := hCore.approximate h
    have hCont : Continuous (screenExp F) := screenExp_continuous F
    apply (Submodule.isClosed_topologicalClosure (realWeightedSpan F A _)).mem_of_tendsto
      (((hCont.tendsto a).comp hx).prodMk_nhds ((hCont.tendsto b).comp hy))
    apply Eventually.of_forall
    intro n
    obtain ⟨r,hr⟩ := graphExists.mp (hxy n).1
    have hh := (hHalf (x n) (J r)).mpr (by simpa only [J.symm_apply_apply] using hr)
    obtain ⟨u,hu,v,hv,he,_⟩ := hh
    exact realWeightedSpan_complexDomain F A _ hDom (hxy n).2 ⟨u,hu,v,hv,he⟩
  · apply closure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨a,_,b,h,rfl⟩
    exact Submodule.subset_span ⟨a,b,h,rfl⟩

end QG.Scalar.Laboratory.Enlargement
