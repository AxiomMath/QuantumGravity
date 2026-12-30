import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterCore
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaPolar
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaInvolution

/-! The actual vacuum modular conjugation on the enlarged commutant. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open QG.Scalar.Geometry.NativeCoherentAnalytic (sectors)
open private screenAlgebra vacuumFixedSpace_graph vacuumFixedSpace_closed
  commutantFixedSpace_separated commutant_zero commutant_add commutant_smul
  commutant_adjoint generated_adjoint vacuumGraph_zero vacuumGraph_add vacuumGraph_smul
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureVacuumTomita
open private screenWeyl_complement_mem standard_complexDomain_dense
  screenExp_continuous from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private tomita_polar_of_root from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaPolar
open private anti_inner from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
open private expQuarter_graph_of_half enclosureExp_reverse from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody
open private screenExp_zero normalizedWeyl_mem_of_commutes from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent
open private screenExp_denseDomain_total from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWeighted

variable {K : Hilbert} {hbar : ℝ}
local instance : CompleteSpace dialScreen := areaEnclosureScreenHilbert.complete
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

private theorem root_denseRange_of_strict (D : Spectrum K)
    (hStrict : ∀ v : K.E, ∀ᵐ k ∂D.law v, 0 < k) :
    DenseRange D.root.toFun := by
  let f (k : ℝ) : ℂ := Real.sqrt k
  let g (k : ℝ) : ℂ := ((Real.sqrt k)⁻¹ : ℝ)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hd : Dense ((D.mult g).domain : Set K.E) :=
    (D.real (fun k => (Real.sqrt k)⁻¹) (by fun_prop)).dense_domain
  apply hd.mono
  intro v hv
  obtain ⟨r,hr⟩ := graphExists.mp hv
  have hone : Graph (D.mult (f*g)) v v := by
    apply (graphCongr D (hf.mul hg) (show Measurable (1 : ℝ → ℂ) from measurable_const) ?_).mpr
      (graphOne D v)
    filter_upwards [hStrict v] with k hk
    change (Real.sqrt k : ℂ) * ((Real.sqrt k)⁻¹ : ℝ) = 1
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hk).ne', Complex.ofReal_one]
  have h := (graphProduct hg hf hr).mpr hone
  exact ⟨⟨r,h.choose⟩,h.2⟩

private theorem quarterSymbol_square :
    commutantQuarterSymbol * commutantQuarterSymbol = (fun k => (Real.sqrt k : ℂ)) := by
  funext k
  change (Real.sqrt (Real.sqrt k) : ℂ) * (Real.sqrt (Real.sqrt k) : ℂ) = (Real.sqrt k : ℂ)
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg k)]

theorem commutantVacuum_polar (F : Fock K hbar) (S : StandardSubspace dialScreen)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J₁ : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toClosedSubmodule.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J₁.symm a)) :
    ∃ (D : Spectrum K) (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E),
      D.nonnegative ∧ (∀ v : K.E, ∀ᵐ u ∂D.law v, 0 < u) ∧
      (∀ v w : K.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph F S.toClosedSubmodule ∧
          ∀ y y' : K.E, (y,y') ∈ commutantVacuumGraph F S.toClosedSubmodule →
            ⟪v',y'⟫_ℂ = ⟪y,w⟫_ℂ) ∧
      coherentWeightGraph F (KR.mult (enclosureExpSymbol (1 / 4))) =
        ((D.mult commutantQuarterSymbol).graph : Set (K.E × K.E)) ∧
      (∀ v a : K.E, (v,a) ∈ commutantVacuumGraph F S.toClosedSubmodule ↔
        Graph D.root v (J.symm a)) ∧
      (∀ a : dialScreen, J (screenExp F a) = screenExp F (-J₁ a)) ∧
      Function.Involutive J ∧ J F.o = F.o := by
  let M := commutant (screenAlgebra F S.toClosedSubmodule)
  let V := vacuumFixedSpace F M (commutant_zero _) (fun _ _ => commutant_add) (fun z _ h => commutant_smul z h)
  have he : tomitaGraph V = commutantVacuumGraph F S.toClosedSubmodule :=
    vacuumFixedSpace_graph F M _ _ _ (fun _ h => commutant_adjoint
      (fun _ hA => generated_adjoint hA) h)
  have hd : Dense (Prod.fst '' tomitaGraph V) := by
    rw [he]
    have ht := screenWeyl_vacuum_total F S.symplComp.toClosedSubmodule.toSubmodule
      (standard_complexDomain_dense S.symplComp)
    apply (totalSpan _).mp ht |>.mono
    intro v hv
    change v ∈ Submodule.span ℂ (range fun a : S.symplComp.toClosedSubmodule =>
      screenWeyl F a F.o) at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
        obtain ⟨a,rfl⟩ := hv
        exact ⟨_,subset_closure ⟨unitaryOp (screenWeyl F a),
          screenWeyl_complement_mem F S.toClosedSubmodule,rfl⟩,rfl⟩
    | zero => exact ⟨(0,0),vacuumGraph_zero F M (commutant_zero _),rfl⟩
    | add u v _ _ hu hv =>
        obtain ⟨⟨_,a⟩,ha,rfl⟩ := hu
        obtain ⟨⟨_,b⟩,hb,rfl⟩ := hv
        exact ⟨_,vacuumGraph_add F M (fun _ _ => commutant_add) ha hb,rfl⟩
    | smul z v _ hv =>
        obtain ⟨⟨_,a⟩,ha,rfl⟩ := hv
        exact ⟨_,vacuumGraph_smul F M (fun z _ h => commutant_smul z h) z ha,rfl⟩
  obtain ⟨D,hn,hpos,hgraph,hDom,hNorm⟩ := tomita_positiveSpectrum V
    (vacuumFixedSpace_closed F M _ _ _) (commutantFixedSpace_separated F S) hd (sectors F).mateEquiv
  obtain ⟨J,hJ⟩ := tomita_polar_of_root (Y := K) V (vacuumFixedSpace_closed F M _ _ _) hd
    (sectors F).mateEquiv _ (root_denseRange_of_strict D hpos) hDom hNorm
  have hD (v w : K.E) := hgraph v w
  simp only [he] at hD hJ
  have hQuarter := commutantModular_quarter_graph_eq F S.toClosedSubmodule D hn hD KR J₁ hPolar
  have hLift {a b : dialScreen} (hab : Graph (KR.mult (enclosureExpSymbol (1 / 4))) a b) :
      Graph (D.mult commutantQuarterSymbol) (screenExp F a) (screenExp F b) := by
    apply graphMem.mpr
    change (screenExp F a,screenExp F b) ∈ ((D.mult commutantQuarterSymbol).graph : Set _)
    rw [← hQuarter]
    exact subset_closure (Submodule.subset_span ⟨a,b,hab,rfl⟩)
  have hDense : DenseRange (KR.mult (enclosureExpSymbol (1 / 2))).toFun := by
    have hd' : Dense ((KR.mult (enclosureExpSymbol (-(1 / 2)))).domain : Set dialScreen) :=
      (KR.real (fun k => Real.exp (-(1 / 2) * k)) (by fun_prop)).dense_domain
    apply hd'.mono
    intro v hv
    obtain ⟨a,ha⟩ := graphExists.mp hv
    have h := (enclosureExp_reverse KR (1 / 2) a v).mpr ha
    exact ⟨⟨a,h.choose⟩,h.2⟩
  have hExp (r : dialScreen) : J (screenExp F r) = screenExp F (-J₁ r) := by
    have hc : IsClosed {r | J (screenExp F r) = screenExp F (-J₁ r)} :=
      isClosed_eq (J.continuous.comp (screenExp_continuous F))
        ((screenExp_continuous F).comp J₁.continuous.neg)
    refine hDense.induction ?_ hc r
    rintro _ ⟨a,rfl⟩
    let b := (KR.mult (enclosureExpSymbol (1 / 2))).toFun a
    have hab : Graph (KR.mult (enclosureExpSymbol (1 / 2))) a b := ⟨a.property,rfl⟩
    have hT := (complementary_tomita_polar S.toClosedSubmodule KR J₁ hPolar a (J₁ b)).mpr
      (by simpa only [J₁.symm_apply_apply] using hab)
    obtain ⟨q,haq,hqb⟩ := expQuarter_graph_of_half KR hab
    have hRoot : Graph D.root (screenExp F a) (screenExp F b) := by
      have h := (graphProduct commutantQuarterSymbol_measurable commutantQuarterSymbol_measurable
        (hLift haq)).mp (hLift hqb)
      rwa [quarterSymbol_square] at h
    have hEq := graphUnique hRoot ((hJ _ _).mp (commutantVacuumGraph_exp_tomita F _ hT))
    rw [hEq, J.apply_symm_apply]
  have he₁ : enclosureExpSymbol (-(1/2)) = (fun t => (Real.exp (-t/2) : ℂ)) := by
    funext t
    unfold enclosureExpSymbol
    congr 2
    ring
  have hJ₁ := tomita_logitPolar_involutive KR S.toClosedSubmodule.toSubmodule J₁
    (he₁ ▸ hPolar)
  have hInv : Function.Involutive J := by
    intro v
    let I : PartialOp areaEnclosureScreenHilbert := KR.mult 1
    have hI : Dense (I.domain : Set dialScreen) := by
      apply dense_univ.mono
      intro a _
      exact (graphOne KR a).choose
    have htotal := screenExp_denseDomain_total F I hI
    have hDenseExp : Dense (Submodule.span ℂ (range (screenExp F)) : Set K.E) :=
      ((totalSpan _).mp htotal).mono (Submodule.span_mono (by
        rintro _ ⟨a,rfl⟩
        exact ⟨a,rfl⟩))
    have hS : ∀ w ∈ Submodule.span ℂ (range (screenExp F)), J (J w) = w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨a,rfl⟩
        rw [hExp, hExp, map_neg, neg_neg, hJ₁]
      | zero => simp only [map_zero]
      | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
      | smul z w _ hw => simp only [map_smulₛₗ, Complex.conj_conj, hw]
    have hc : IsClosed {v | J (J v) = v} :=
      isClosed_eq (J.continuous.comp J.continuous) continuous_id
    exact hDenseExp.induction hS hc v
  refine ⟨D,J,hn,hpos,hD,hQuarter,hJ,hExp,hInv,?_⟩
  rw [← screenExp_zero F, hExp, map_zero, neg_zero]

end QG.Scalar.Laboratory.Enlargement
