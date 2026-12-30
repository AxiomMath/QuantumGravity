import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureVacuumPolar

/-! The exact vacuum fourth-root norm of the finite commutant Weyl product. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private anti_inner from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
open private quarterSymbol_square from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureVacuumPolar
open private graphReal graphReal_pair from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureStandardSum
open private screenAlgebra commutant_zero commutant_add commutant_smul
  commutant_adjoint generated_adjoint from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureVacuumTomita
open private screenWeyl_complement_mem screenWeyl_mem_generated from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private normalizedWeyl_mem_of_commutes from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent
open private expQuarter_graph_of_half enclosureExp_reverse from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody
open private screenExp_denseDomain_total from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWeighted

variable {K : Hilbert} {hbar : ℝ}
local instance : CompleteSpace dialScreen := areaEnclosureScreenHilbert.complete
set_option maxHeartbeats 1800000

/-- The pairing for the spectral quarter power, including for a spectrum
with a zero spectral projection. -/
theorem quarterNormSq_eq_rootPair (D : Spectrum K) {u q r : K.E}
    (hq : Graph (D.mult commutantQuarterSymbol) u q)
    (hr : Graph D.root u r) :
    ‖q‖ ^ 2 = (⟪u,r⟫_ℂ).re := by
  have hqr : Graph (D.mult commutantQuarterSymbol) q r := by
    apply (graphProduct commutantQuarterSymbol_measurable commutantQuarterSymbol_measurable hq).mpr
    rwa [quarterSymbol_square]
  have hs := symmetricOfSelfAdjoint
    (D.real (fun t => Real.sqrt (Real.sqrt t)) (by fun_prop))
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (x := q), symmetricPair hs hq hqr]
  rfl

/-- The quarter graph contains the domain of the half-power graph. -/
theorem quarterGraph_of_root (D : Spectrum K) (hD : D.nonnegative)
    {u r : K.E} (hr : Graph D.root u r) :
    ∃ q : K.E, Graph (D.mult commutantQuarterSymbol) u q := by
  apply graphExists.mp
  rw [D.domain _ commutantQuarterSymbol_measurable]
  let := D.finite u
  have hi := (rootDom hD u).mp hr.choose
  apply ((integrable_const (1 : ℝ)).add hi).mono'
    (commutantQuarterSymbol_measurable.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [positiveAE hD u] with k hk
  change ‖‖(Real.sqrt (Real.sqrt k) : ℂ)‖ ^ 2‖ ≤ 1 + k
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h := Real.sq_sqrt hk
  nlinarith [sq_nonneg (Real.sqrt k - 1)]

private theorem conjugate_label_mem {H : Hilbert} (S : ClosedSubmodule ℝ H.E)
    (KR : Spectrum H)
    (J₁ : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E)
    (hPolar : ∀ v a : H.E, (v,a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J₁.symm a))
    {a : H.E} (ha : a ∈ S.symplComp) : -J₁ a ∈ S := by
  have he₁ : enclosureExpSymbol (-(1/2)) = (fun t => (Real.exp (-t/2) : ℂ)) := by
    funext t
    unfold enclosureExpSymbol
    congr 2
    ring
  have hSymm := tomita_logitPolar_involutive KR S.toSubmodule J₁ (he₁ ▸ hPolar)
  have hInv (b : H.E) : J₁.symm b = J₁ b :=
    J₁.injective ((J₁.apply_symm_apply b).trans (hSymm b).symm)
  have hTom : (a,a) ∈ tomitaGraph S.symplComp.toSubmodule := by
    refine ⟨a,ha,0,S.symplComp.toSubmodule.zero_mem,?_,?_⟩
    · change a = a + Complex.I • (0 : H.E)
      rw [smul_zero,add_zero]
    · change a = a - Complex.I • (0 : H.E)
      rw [smul_zero,sub_zero]
  have hHalf := (complementary_tomita_polar S KR J₁ hPolar a a).mp hTom
  have hNeg := (enclosureExp_reverse KR (1 / 2) a (J₁.symm a)).mp hHalf
  have hFix : (J₁ a,J₁ a) ∈ tomitaGraph S.toSubmodule := by
    apply (hPolar _ _).mpr
    rw [J₁.symm_apply_apply, ← hInv a]
    exact hNeg
  obtain ⟨x,hx,y,_,he,hf⟩ := hFix
  change J₁ a = x + Complex.I • y at he
  change J₁ a = x - Complex.I • y at hf
  have hEq : J₁ a = x := by
    calc
      J₁ a = graphReal (J₁ a,J₁ a) := by
        symm
        unfold graphReal
        rw [← two_smul ℂ, smul_smul]
        norm_num
      _ = x := (congrArg graphReal (Prod.ext he hf)).trans (graphReal_pair x y)
  rw [hEq]
  exact S.toSubmodule.neg_mem hx

private theorem screenConjugation_weyl (F : Fock K hbar)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E)
    (J₁ : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hExp : ∀ a : dialScreen, J (screenExp F a) = screenExp F (-J₁ a))
    (KR : Spectrum areaEnclosureScreenHilbert) (a : dialScreen) (u : K.E) :
    J (screenCoherentWeyl F a u) = screenCoherentWeyl F (-J₁ a) (J u) := by
  let I : PartialOp areaEnclosureScreenHilbert := KR.mult 1
  have hI : Dense (I.domain : Set dialScreen) :=
    dense_univ.mono fun a _ => (graphOne KR a).choose
  have htotal := screenExp_denseDomain_total F I hI
  have hd : Dense (Submodule.span ℂ (range (screenExp F)) : Set K.E) :=
    ((totalSpan _).mp htotal).mono (Submodule.span_mono (by
      rintro _ ⟨b,rfl⟩
      exact ⟨b,rfl⟩))
  have hc : IsClosed {u | J (screenCoherentWeyl F a u) = screenCoherentWeyl F (-J₁ a) (J u)} :=
    isClosed_eq (J.continuous.comp (screenCoherentWeyl F a).continuous)
      ((screenCoherentWeyl F (-J₁ a)).continuous.comp J.continuous)
  refine hd.induction ?_ hc u
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨b,rfl⟩
    change J (screenCoherentWeyl F a (screenExp F b)) =
      screenCoherentWeyl F (-J₁ a) (J (screenExp F b))
    rw [screenCoherentWeyl_apply_exp, map_smulₛₗ, hExp, hExp,
      screenCoherentWeyl_apply_exp, inner_neg_left, inner_neg_right,
      neg_neg, anti_inner, ← Complex.exp_conj, map_neg, map_add, neg_add]
  | zero =>
    change J (screenCoherentWeyl F a 0) = screenCoherentWeyl F (-J₁ a) (J 0)
    simp only [map_zero]
  | add u v _ _ hu hv =>
    change J (screenCoherentWeyl F a u) = screenCoherentWeyl F (-J₁ a) (J u) at hu
    change J (screenCoherentWeyl F a v) = screenCoherentWeyl F (-J₁ a) (J v) at hv
    change J (screenCoherentWeyl F a (u+v)) = screenCoherentWeyl F (-J₁ a) (J (u+v))
    simp only [map_add, hu, hv]
  | smul z u _ hu =>
    change J (screenCoherentWeyl F a u) = screenCoherentWeyl F (-J₁ a) (J u) at hu
    change J (screenCoherentWeyl F a (z • u)) = screenCoherentWeyl F (-J₁ a) (J (z • u))
    rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hu]

private theorem oppositeWeyl_mem_generated (F : Fock K hbar)
    (S : ClosedSubmodule ℝ dialScreen) {a : dialScreen} (ha : a ∈ S) :
    screenCoherentWeyl F a ∈ screenAlgebra F S := by
  exact commutant_smul _ (screenWeyl_mem_generated F S.toSubmodule ⟨a,ha⟩)

private theorem commutant_sum_mem {M : Algebra K} {ι : Type*} (s : Finset ι)
    (f : ι → Op K) (h : ∀ i ∈ s, f i ∈ commutant M) :
    ∑ i ∈ s, f i ∈ commutant M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact commutant_zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact commutant_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem commutant_weylSum_mem (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → dialScreen)
    (ha : ∀ i ∈ s, a i ∈ S.symplComp) :
    ∑ i ∈ s, c i • screenCoherentWeyl F (a i) ∈
      commutant (generated (screenWeylGenerators F S.toSubmodule)) := by
  apply commutant_sum_mem
  intro i hi
  exact commutant_smul _ (normalizedWeyl_mem_of_commutes F
    (screenWeyl_complement_mem F S (b := ⟨a i,ha i hi⟩)))

private theorem apply_adjoint_mul (B : Op K) (x y : K.E) :
    ⟪B x,B y⟫_ℂ = ⟪B.adjoint (B x),y⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- The vacuum modular quarter norm equals the ordinary Hilbert norm
of the conjugated Weyl product on the same vacuum. -/
theorem commutantVacuum_fourth_of_weylSum (F : Fock K hbar)
    (S : ClosedSubmodule ℝ dialScreen)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J₁ : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J₁.symm a))
    (D : Spectrum K) (hD : D.nonnegative) (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E)
    (hJ : ∀ v a : K.E, (v,a) ∈ commutantVacuumGraph F S ↔ Graph D.root v (J.symm a))
    (hExp : ∀ a : dialScreen, J (screenExp F a) = screenExp F (-J₁ a))
    (hInv : Function.Involutive J) (hVac : J F.o = F.o)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → dialScreen)
    (ha : ∀ i ∈ s, a i ∈ S.symplComp) :
    let B := ∑ i ∈ s, c i • screenCoherentWeyl F (a i)
    ∃ q, Graph (D.mult commutantQuarterSymbol) (B.adjoint (B F.o)) q ∧
      ‖B (J (B F.o))‖ = ‖q‖ := by
  classical
  intro B
  let M := screenAlgebra F S
  let C := ∑ i ∈ s, conj (c i) • screenCoherentWeyl F (-J₁ (a i))
  have hB : B ∈ commutant M := commutant_weylSum_mem F S s c a ha
  have hC : C ∈ M := by
    apply commutant_sum_mem
    intro i hi
    exact commutant_smul _ (oppositeWeyl_mem_generated F S
      (conjugate_label_mem S KR J₁ hPolar (ha i hi)))
  have hJB (u : K.E) : J (B u) = C (J u) := by
    simp only [B,C,sum_apply,smul_apply,
      map_sum,map_smulₛₗ,screenConjugation_weyl F J J₁ hExp KR]
  let X := B.adjoint * B
  have hX : X ∈ commutant M := by
    have hBs : B.adjoint ∈ commutant M :=
      commutant_adjoint (fun _ h => generated_adjoint h) hB
    exact fun T hT => (hBs T hT).mul_left (hB T hT)
  have hXs : X.adjoint = X := by
    change star (star B * B) = star B * B
    rw [star_mul, star_star]
  have hxPair : (X F.o,X F.o) ∈ commutantVacuumGraph F S :=
    subset_closure ⟨X,hX,by change (X F.o,X.adjoint F.o) = _; rw [hXs]⟩
  have hSymm (u : K.E) : J.symm u = J u :=
    J.injective ((J.apply_symm_apply u).trans (hInv u).symm)
  have hxRoot : Graph D.root (X F.o) (J (X F.o)) := by
    rw [← hSymm]
    exact (hJ _ _).mp hxPair
  obtain ⟨q,hq⟩ := quarterGraph_of_root D hD hxRoot
  refine ⟨q,hq,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [quarterNormSq_eq_rootPair D hq hxRoot, norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hCX : X (J (B F.o)) = C (X F.o) := by
    rw [hJB,hVac]
    exact DFunLike.congr_fun (hX C hC).eq F.o
  calc
    (⟪B (J (B F.o)),B (J (B F.o))⟫_ℂ).re =
        (⟪J (B F.o),X (J (B F.o))⟫_ℂ).re := by
      change _ = (⟪J (B F.o), B.adjoint (B (J (B F.o)))⟫_ℂ).re
      rw [ContinuousLinearMap.adjoint_inner_right]
    _ = (⟪J (B F.o),J (B (J (X F.o)))⟫_ℂ).re := by
      rw [hCX,hJB (J (X F.o)),hInv]
    _ = (⟪X F.o,J (X F.o)⟫_ℂ).re := by
      rw [anti_inner,Complex.conj_re,apply_adjoint_mul]
      rfl

end QG.Scalar.Laboratory.Enlargement
