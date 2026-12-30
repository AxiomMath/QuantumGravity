import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureVacuumTomita
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody
import QG.Spectral.Powers
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The actual ordinary coherent action of the commutant modular operator. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private screenExp_analytic_line frequently_real_approach screenWeyl_mem_generated
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private pairMap realCommutant from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOccupation
open private vacuumGraph_smul commutant_smul screenAlgebra from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureVacuumTomita
open private enclosureExpSymbol_mul from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody

variable {H : Hilbert} {hbar : ℝ}

set_option maxHeartbeats 1500000

private abbrev Pair (H : Hilbert) := WithLp 2 (H.E × H.E)

private def pairedClosure (F : Fock H hbar) (M : Algebra H) : Submodule ℝ (Pair H) :=
  (Submodule.map (pairMap F) (realCommutant M)).topologicalClosure

private theorem pairedClosure_mem_iff (F : Fock H hbar) (M : Algebra H) (p : Pair H) :
    p ∈ pairedClosure F M ↔ p.ofLp ∈ vacuumPairGraph F (commutant M) := by
  let V := Submodule.map (pairMap F) (realCommutant M)
  let U := (WithLp.prodContinuousLinearEquiv 2 ℝ H.E H.E).toHomeomorph
  have h : U '' (V : Set (Pair H)) =
      (fun T : Op H => (T F.o,T.adjoint F.o)) '' commutant M := by
    ext v
    constructor
    · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
      exact ⟨T,hT,rfl⟩
    · rintro ⟨T,hT,rfl⟩
      exact ⟨pairMap F T,⟨T,hT,rfl⟩,rfl⟩
  change p ∈ closure (V : Set (Pair H)) ↔ U p ∈ closure _
  rw [← h, ← U.image_closure, U.injective.mem_set_image]

private theorem analytic_conjugations {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ) :
    AnalyticOnNhd ℂ (fun z => conj (f (conj z))) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  apply Differentiable.differentiableOn
  intro z
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact mem_compl_singleton_iff.mpr (fun h => (mem_compl_singleton_iff.mp hw) (star_injective h))
  have hd := (hf (conj z) (mem_univ _)).differentiableAt.hasDerivAt.tendsto_slope
  have hh := (Complex.continuous_conj.tendsto _).comp (hd.comp ht)
  apply HasDerivAt.differentiableAt (f' := conj (deriv f (conj z)))
  rw [hasDerivAt_iff_tendsto_slope]
  convert hh using 1
  funext w
  simp [Function.comp_def, slope, smul_eq_mul, map_sub, map_mul, map_inv₀]

set_option maxHeartbeats 1400000 in
private theorem vacuumGraph_exp_complex_line (F : Fock H hbar) (M : Algebra H)
    (S : Submodule ℝ dialScreen)
    (hReal : ∀ u : S, (screenExp F (u : dialScreen), screenExp F (-(u : dialScreen))) ∈
       vacuumPairGraph F (commutant M))
    (u v : S) (z : ℂ) :
    (screenExp F ((u : dialScreen) + z • (v : dialScreen)),
      screenExp F (-(u : dialScreen) + conj z • (-(v : dialScreen)))) ∈
      vacuumPairGraph F (commutant M) := by
  let : InnerProductSpace ℝ (Pair H) := InnerProductSpace.complexToReal
  let V := pairedClosure F M
  let a : dialScreen := u
  let b : dialScreen := v
  let p (z : ℂ) : Pair H := WithLp.toLp 2
    (screenExp F (a + z • b),
      screenExp F (-a + conj z • (-b)))
  change (p z).ofLp ∈ _
  apply (pairedClosure_mem_iff F M (p z)).mp
  change p z ∈ V
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [← V.orthogonal_orthogonal]
  refine (Vᗮ.mem_orthogonal' _).mpr fun w hw => ?_
  let f (z : ℂ) := ⟪w.fst, screenExp F (a + z • b)⟫_ℂ
  let g (z : ℂ) := ⟪w.snd, screenExp F (-a + z • (-b))⟫_ℂ
  let L (z : ℂ) := f z + conj (g (conj z))
  have hf : AnalyticOnNhd ℂ f univ := by
    intro z hz
    exact ((innerSL ℂ w.fst).analyticAt _).comp (screenExp_analytic_line F a b z hz)
  have hg : AnalyticOnNhd ℂ g univ := by
    intro z hz
    exact ((innerSL ℂ w.snd).analyticAt _).comp (screenExp_analytic_line F (-a) (-b) z hz)
  have hF : AnalyticOnNhd ℂ L univ := hf.add (analytic_conjugations hg)
  have hz : L z = 0 := by
    refine hF.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ (0 : ℂ)) ?_ (mem_univ z)
    apply frequently_real_approach.mono
    rintro _ ⟨r, rfl⟩
    have hr : p (r : ℂ) ∈ V := by
      have he : ((u + r • v : S) : dialScreen) =
          a + (r : ℂ) • b := rfl
      apply (pairedClosure_mem_iff F M _).mpr
      simpa only [p, he, Complex.conj_ofReal, smul_neg, neg_add] using hReal (u + r • v)
    have hi : WithLp.toLp 2
        (Complex.I • (p (r : ℂ)).fst, -Complex.I • (p (r : ℂ)).snd) ∈ V := by
      apply (pairedClosure_mem_iff F M _).mpr
      have hp := (pairedClosure_mem_iff F M (p (r : ℂ))).mp hr
      have ht := vacuumGraph_smul F (commutant M) (fun z _ h => commutant_smul z h) Complex.I hp
      rwa [Complex.conj_I] at ht
    have h₁ := (V.mem_orthogonal' _).mp hw _ hr
    have h₂ := (V.mem_orthogonal' _).mp hw _ hi
    change (f (r : ℂ) + g (conj (r : ℂ))).re = 0 at h₁
    change (⟪w.fst, Complex.I • (p (r : ℂ)).fst⟫_ℂ +
      ⟪w.snd, -Complex.I • (p (r : ℂ)).snd⟫_ℂ).re = 0 at h₂
    simp only [inner_smul_right, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, zero_mul, one_mul,
      zero_sub, neg_one_mul] at h₂
    change -(f (r : ℂ)).im - -(g (conj (r : ℂ))).im = 0 at h₂
    apply Complex.ext
    · simpa only [L, Complex.add_re, Complex.conj_re, Complex.zero_re] using h₁
    · simp only [L, Complex.add_im, Complex.conj_im, Complex.zero_im]
      linarith
  rw [real_inner_comm]
  change (f z + g (conj z)).re = 0
  simpa only [L, Complex.add_re, Complex.conj_re, Complex.zero_re] using congrArg Complex.re hz

private theorem vacuumGraph_exp_tomita (F : Fock H hbar) (M : Algebra H)
    (S : Submodule ℝ dialScreen)
    (hReal : ∀ u : S, (screenExp F (u : dialScreen), screenExp F (-(u : dialScreen))) ∈
       vacuumPairGraph F (commutant M))
    {a b : dialScreen} (h : (a,b) ∈ tomitaGraph S) :
    (screenExp F a,screenExp F (-b)) ∈ vacuumPairGraph F (commutant M) := by
  obtain ⟨u,hu,v,hv,rfl,rfl⟩ := h
  simpa only [Complex.conj_I, neg_smul, smul_neg, neg_neg, neg_sub, sub_eq_add_neg, neg_add]
    using vacuumGraph_exp_complex_line F M S hReal ⟨u,hu⟩ ⟨v,hv⟩ Complex.I

/-- Coherent vectors of the one-particle commutant Tomita graph give exact
columns of an operator and its adjoint in the closed vacuum graph. -/
theorem commutantVacuumGraph_exp_tomita (F : Fock H hbar) (S : ClosedSubmodule ℝ dialScreen)
    {a b : dialScreen} (h : (a,b) ∈ tomitaGraph S.symplComp.toSubmodule) :
    (screenExp F a,screenExp F (-b)) ∈ commutantVacuumGraph F S :=
  vacuumGraph_exp_tomita F (screenAlgebra F S) S.symplComp.toSubmodule
    (commutantVacuumGraph_coherent F S) h

/-- The exact corresponding graph on the original Weyl algebra. -/
theorem originalVacuumGraph_exp_tomita (F : Fock H hbar) (S : ClosedSubmodule ℝ dialScreen)
    {a b : dialScreen} (h : (a,b) ∈ tomitaGraph S.toSubmodule) :
    (screenExp F a,screenExp F (-b)) ∈
      vacuumPairGraph F (generated (screenWeylGenerators F S.toSubmodule)) := by
  apply vacuumGraph_exp_tomita F _ S.toSubmodule _ h
  intro a
  apply subset_closure
  have hW := screenWeyl_mem_generated F S.toSubmodule a
  refine ⟨screenCoherentWeyl F a, commutant_smul _ hW, ?_⟩
  exact Prod.ext (screenCoherentWeyl_vacuum F a)
    ((congrArg (fun T : Op H => T F.o) (screenCoherentWeyl_adjoint F a)).trans
      (screenCoherentWeyl_vacuum F (-(a : dialScreen))))

/-- The actual full positive commutant modular operator takes an
exponential vector to the exponential vector of the one-body inverse
logit multiplier. -/
theorem commutantModular_exp (F : Fock H hbar) (S : ClosedSubmodule ℝ dialScreen)
    (D : Spectrum H)
    (hD : ∀ v w : H.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph F S ∧
          ∀ y y' : H.E, (y,y') ∈ commutantVacuumGraph F S → ⟪v',y'⟫_ℂ = ⟪y,w⟫_ℂ)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J.symm a))
    {a r w : dialScreen}
    (hr : Graph (KR.mult (enclosureExpSymbol (1 / 2))) a r)
    (hw : Graph (KR.mult (enclosureExpSymbol 1)) a w) :
    Graph D.operator (screenExp F a) (screenExp F w) := by
  let b := J r
  have hb : (a,b) ∈ tomitaGraph S.symplComp.toSubmodule := by
    apply (complementary_tomita_polar S KR J hPolar a b).mpr
    simpa only [b, J.symm_apply_apply] using hr
  have hb' : (w,b) ∈ tomitaGraph S.toSubmodule := by
    apply (hPolar w b).mpr
    apply (graphProduct (enclosureExpSymbol_measurable 1)
      (enclosureExpSymbol_measurable (-(1 / 2))) hw).mpr
    rwa [enclosureExpSymbol_mul, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show J.symm b = r from J.symm_apply_apply r]
  have hOpp : (-b,-w) ∈ tomitaGraph S.toSubmodule := by
    obtain ⟨u,hu,v,hv,huv,hvu⟩ := tomitaGraph_involution hb'
    change b = u + Complex.I • v at huv
    change w = u - Complex.I • v at hvu
    exact ⟨-u,S.neg_mem hu,-v,S.neg_mem hv,by rw [huv, neg_add, smul_neg],
      by rw [hvu, neg_sub, smul_neg]; abel_nf⟩
  have hPair := originalVacuumGraph_exp_tomita F S hOpp
  rw [neg_neg] at hPair
  apply (hD _ _).mpr
  exact ⟨_,commutantVacuumGraph_exp_tomita F S hb,
    fun y y' hy => vacuumGraph_opposite_pair F (screenAlgebra F S) hPair hy⟩

/-- The full inverse one-particle multiplier has the announced action
on each physical Fock occupation of the closed commutant operator. -/
theorem commutantModular_occupation (F : Fock H hbar) (S : ClosedSubmodule ℝ dialScreen)
    (D : Spectrum H)
    (hD : ∀ v w : H.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph F S ∧
          ∀ y y' : H.E, (y,y') ∈ commutantVacuumGraph F S → ⟪v',y'⟫_ℂ = ⟪y,w⟫_ℂ)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J.symm a))
    (n : ℕ) {a w : dialScreen} (hw : Graph (KR.mult (enclosureExpSymbol 1)) a w) :
    Graph D.operator (screenExpOccupation F n a) (screenExpOccupation F n w) := by
  apply graphMem.mpr
  apply coherentWeightGraph_le_graph F (KR.mult (enclosureExpSymbol 1)) D.operator
    (multClosed D freqMeas) _ (coherentWeightGraph_occupation F _ hw n)
  intro u v hv
  have hMeas := (enclosureExpSymbol_measurable 1).add (bbOne (X := ℝ)).1
  obtain ⟨r,hr,_⟩ := graphOfDomination (enclosureExpSymbol_measurable (1 / 2))
    hMeas (graphAdd (enclosureExpSymbol_measurable 1) (bbOne (X := ℝ)).1 hv
      (graphOne KR u)) zero_le_one (Filter.Eventually.of_forall fun k => by
      change ‖(Real.exp ((1 / 2 : ℝ) * k) : ℂ)‖ ≤ 1 * ‖(Real.exp (1 * k) : ℂ) + 1‖
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, one_mul]
      simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.norm_of_nonneg (show 0 ≤ Real.exp k + 1 by positivity), one_mul]
      have hsq : Real.exp ((1 / 2 : ℝ) * k) ^ 2 = Real.exp k := by
        rw [pow_two, ← Real.exp_add, show (1 / 2 : ℝ) * k + (1 / 2 : ℝ) * k = k by ring]
      nlinarith [sq_nonneg (Real.exp ((1 / 2 : ℝ) * k) - 1)])
  exact commutantModular_exp F S D hD KR J hPolar hr hv

end QG.Scalar.Laboratory.Enlargement
