import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOccupationWeight
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
import QG.Boson.WhiteActions

/-! The genuine closed vacuum graph and its positive modular spectrum. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private standard_complexDomain_dense screenWeyl_complement_mem from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open QG.Scalar.Geometry.NativeCoherentAnalytic (sectors)

variable {K : Hilbert} {hbar : ℝ}
local instance : CompleteSpace dialScreen := areaEnclosureScreenHilbert.complete
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

def vacuumPairGraph (F : Fock K hbar) (M : Algebra K) : Set (K.E × K.E) :=
  closure ((fun T : Op K => (T F.o,T.adjoint F.o)) '' M)

private theorem pairGraph_iff (F : Fock K hbar) (M : Algebra K) (p : K.E × K.E) :
    p ∈ vacuumPairGraph F M ↔ p ∈ closure ((fun T : Op K => (T F.o,(star T) F.o)) '' M) := Iff.rfl

private theorem commutant_zero (M : Algebra K) : (0 : Op K) ∈ commutant M :=
  fun _ _ => Commute.zero_left _

private theorem commutant_add {M : Algebra K} {A B : Op K}
    (hA : A ∈ commutant M) (hB : B ∈ commutant M) : A+B ∈ commutant M :=
  fun T hT => (hA T hT).add_left (hB T hT)

private theorem commutant_smul {M : Algebra K} {A : Op K} (z : ℂ)
    (hA : A ∈ commutant M) : z • A ∈ commutant M := by
  intro T hT
  show (z • A) * T = T * (z • A)
  rw [smul_mul_assoc, mul_smul_comm, (hA T hT).eq]

private theorem commutant_adjoint {M : Algebra K}
    (hM : ∀ A ∈ M, (star A) ∈ M) {A : Op K} (hA : A ∈ commutant M) :
    (star A) ∈ commutant M := by
  intro T hT
  simpa only [star_star] using (hA (star T) (hM T hT)).star_left

private theorem generated_adjoint {M : Algebra K} {A : Op K} (hA : A ∈ generated M) :
    (star A) ∈ generated M := by
  apply commutant_adjoint _ hA
  intro B hB
  apply commutant_adjoint _ hB
  rintro T (hT | ⟨T,hT,rfl⟩)
  · exact Or.inr ⟨T,hT,rfl⟩
  · apply Or.inl
    change star (star T) ∈ M
    rwa [star_star]

private theorem vacuumGraph_zero (F : Fock K hbar) (M : Algebra K)
    (hM : (0 : Op K) ∈ M) : (0,0) ∈ vacuumPairGraph F M := by
  apply subset_closure
  exact ⟨0,hM,by simp⟩

private theorem vacuumGraph_add (F : Fock K hbar) (M : Algebra K)
    (hM : ∀ A B, A ∈ M → B ∈ M → A+B ∈ M)
    {p q : K.E × K.E} (hp : p ∈ vacuumPairGraph F M) (hq : q ∈ vacuumPairGraph F M) :
    p + q ∈ vacuumPairGraph F M := by
  let C := (fun T : Op K => (T F.o,(star T) F.o)) '' M
  change p+q ∈ closure C
  have hc : MapsTo (fun x : (K.E × K.E) × (K.E × K.E) => x.1 + x.2) (C ×ˢ C) C := by
    rintro ⟨_,_⟩ ⟨⟨A,hA,rfl⟩,⟨B,hB,rfl⟩⟩
    refine ⟨A+B,hM A B hA hB,?_⟩
    change ((A+B) F.o,(star (A+B)) F.o) = (A F.o + B F.o,(star A) F.o + (star B) F.o)
    rw [star_add]
    rfl
  exact (hc.closure (continuous_fst.add continuous_snd)) (x := (p,q)) (by
    rw [closure_prod_eq]
    exact ⟨hp,hq⟩)

private theorem vacuumGraph_smul (F : Fock K hbar) (M : Algebra K)
    (hM : ∀ z : ℂ, ∀ A ∈ M, z • A ∈ M)
    (z : ℂ) {u v : K.E} (h : (u,v) ∈ vacuumPairGraph F M) :
    (z • u,conj z • v) ∈ vacuumPairGraph F M := by
  apply closure_minimal _ (isClosed_closure.preimage ((continuous_fst.const_smul z).prodMk
    (continuous_snd.const_smul (conj z)))) h
  rintro _ ⟨A,hA,rfl⟩
  apply subset_closure
  refine ⟨z • A,hM z A hA,?_⟩
  change ((z • A) F.o,(star (z • A)) F.o) = _
  rw [star_smul]
  rfl

private theorem vacuumGraph_swap (F : Fock K hbar) (M : Algebra K)
    (hM : ∀ A ∈ M, (star A) ∈ M)
    {u v : K.E} (h : (u,v) ∈ vacuumPairGraph F M) :
    (v,u) ∈ vacuumPairGraph F M := by
  apply closure_minimal _ (isClosed_closure.preimage continuous_swap) h
  rintro _ ⟨A,hA,rfl⟩
  apply subset_closure
  refine ⟨star A,hM _ hA,?_⟩
  change ((star A) F.o,(star (star A)) F.o) = _
  rw [star_star]
  rfl

def vacuumFixedSpace (F : Fock K hbar) (M : Algebra K)
    (hz : (0 : Op K) ∈ M) (hadd : ∀ A B, A ∈ M → B ∈ M → A+B ∈ M)
    (hsmul : ∀ z : ℂ, ∀ A ∈ M, z • A ∈ M) : Submodule ℝ K.E where
  carrier := {u | (u,u) ∈ vacuumPairGraph F M}
  zero_mem' := vacuumGraph_zero F M hz
  add_mem' := fun hu hv => vacuumGraph_add F M hadd hu hv
  smul_mem' := by
    intro r a ha
    change (r • a,r • a) ∈ vacuumPairGraph F M
    simpa only [Complex.conj_ofReal, Complex.coe_smul] using
      vacuumGraph_smul F M hsmul (r : ℂ) ha

private theorem vacuumFixedSpace_closed (F : Fock K hbar) (M : Algebra K) (hz) (hadd) (hsmul) :
    IsClosed (vacuumFixedSpace F M hz hadd hsmul : Set K.E) :=
  isClosed_closure.preimage (continuous_id.prodMk continuous_id)

private theorem vacuumFixedSpace_graph (F : Fock K hbar) (M : Algebra K) (hz) (hadd) (hsmul)
    (hstar : ∀ A ∈ M, (star A) ∈ M) :
    tomitaGraph (vacuumFixedSpace F M hz hadd hsmul) = vacuumPairGraph F M := by
  ext ⟨u,v⟩
  constructor
  · rintro ⟨a,ha,b,hb,rfl,rfl⟩
    have hb' := vacuumGraph_smul F M hsmul Complex.I hb
    rw [Complex.conj_I, neg_smul] at hb'
    simpa only [Prod.mk_add_mk, sub_eq_add_neg] using vacuumGraph_add F M hadd ha hb'
  · intro h
    let a := (2 : ℂ)⁻¹ • (u+v)
    let b := (-Complex.I / 2) • (u-v)
    have hSwap := vacuumGraph_swap F M hstar h
    have ha : (a,a) ∈ vacuumPairGraph F M := by
      have h' := vacuumGraph_add F M hadd h hSwap
      have ha' := vacuumGraph_smul F M hsmul ((2 : ℂ)⁻¹)
        (show (u+v,v+u) ∈ vacuumPairGraph F M from h')
      simpa only [a, map_inv₀, map_ofNat, add_comm v u] using ha'
    have hb : (b,b) ∈ vacuumPairGraph F M := by
      have hNeg := vacuumGraph_smul F M hsmul (-1 : ℂ) hSwap
      simp only [map_neg, map_one] at hNeg
      have h' := vacuumGraph_add F M hadd h hNeg
      have hb' := vacuumGraph_smul F M hsmul (-Complex.I / 2)
        (show (u+(-1 : ℂ) • v,v+(-1 : ℂ) • u) ∈ vacuumPairGraph F M from h')
      simp only [map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat, neg_one_smul,
        ← sub_eq_add_neg, ← neg_sub u v, smul_neg, ← neg_smul, ← neg_div] at hb'
      exact hb'
    refine ⟨a,ha,b,hb,?_,?_⟩
    · have hI : Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ := by
        rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_div]
      simp only [a,b,smul_smul,hI,smul_add,smul_sub]
      module
    · have hI : Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ := by
        rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_div]
      simp only [a,b,smul_smul,hI,smul_add,smul_sub]
      module

private abbrev screenAlgebra (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen) : Algebra K :=
  generated (screenWeylGenerators F S.toSubmodule)

private theorem commutantFixedSpace_separated (F : Fock K hbar) (S : StandardSubspace dialScreen) :
    let M := commutant (screenAlgebra F S.toClosedSubmodule)
    Separated (vacuumFixedSpace F M (commutant_zero _) (fun _ _ => commutant_add) (fun z _ h => commutant_smul z h)) := by
  intro M a ha b hb hZero
  change (a,a) ∈ vacuumPairGraph F M at ha
  change (b,b) ∈ vacuumPairGraph F M at hb
  have h := vacuumGraph_smul F M (fun z _ hb => commutant_smul z hb) Complex.I hb
  rw [Complex.conj_I, neg_smul] at h
  have hPair := vacuumGraph_add F M (fun _ _ => commutant_add) ha h
  change (a+Complex.I • b,a + -(Complex.I • b)) ∈ commutantVacuumGraph F S.toClosedSubmodule at hPair
  rw [hZero] at hPair
  have h0 : ((0 : K.E),0) ∈ commutantVacuumGraph F S.toClosedSubmodule :=
    vacuumGraph_zero F M (commutant_zero _)
  have h' := commutantVacuumGraph_unique F S hPair h0
  have hI : (2 : ℂ) • (Complex.I • b) = 0 := by
    rw [two_smul]
    have he := congrArg (fun x : K.E => x - (a + -(Complex.I • b))) hZero
    rw [h', sub_zero, sub_zero] at he
    have hf : a + Complex.I • b - (a + -(Complex.I • b)) =
        Complex.I • b + Complex.I • b := by abel
    rw [← hf, hZero, h', sub_zero]
  have hb' : b = 0 := (smul_eq_zero.mp ((smul_eq_zero.mp hI).resolve_left (by norm_num))).resolve_left
    Complex.I_ne_zero
  exact ⟨by simpa only [hb', smul_zero, add_zero] using hZero,hb'⟩

/-- The vacuum modular operator of the full commutant, characterized by
the closed graph of the actual operator/adjoint columns. -/
theorem commutantVacuum_spectrum (F : Fock K hbar) (S : StandardSubspace dialScreen) :
    ∃ D : Spectrum K, D.nonnegative ∧ (∀ v : K.E, ∀ᵐ u ∂D.law v, 0 < u) ∧
      ∀ v w : K.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph F S.toClosedSubmodule ∧
          ∀ y y' : K.E, (y,y') ∈ commutantVacuumGraph F S.toClosedSubmodule →
            ⟪v',y'⟫_ℂ = ⟪y,w⟫_ℂ := by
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
  obtain ⟨D,hn,hpos,hgraph,_,_⟩ := tomita_positiveSpectrum V
    (vacuumFixedSpace_closed F M _ _ _) (commutantFixedSpace_separated F S) hd (sectors F).mateEquiv
  exact ⟨D,hn,hpos,fun v w => by rw [← he]; exact hgraph v w⟩

/-- The two actual closed vacuum graphs are paired by the operator
commutation relation, including both independently taken closures. -/
theorem vacuumGraph_opposite_pair (F : Fock K hbar) (M : Algebra K)
    {x x' y y' : K.E} (hx : (x,x') ∈ vacuumPairGraph F M)
    (hy : (y,y') ∈ vacuumPairGraph F (commutant M)) :
    ⟪x,y'⟫_ℂ = ⟪y,x'⟫_ℂ := by
  apply closure_minimal _ (isClosed_eq (continuous_fst.inner continuous_const)
    (continuous_const.inner continuous_snd)) hx
  rintro _ ⟨A,hA,rfl⟩
  apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_snd)
    (continuous_fst.inner continuous_const)) hy
  rintro _ ⟨B,hB,rfl⟩
  change ⟪A F.o,B.adjoint F.o⟫_ℂ = ⟪B F.o,A.adjoint F.o⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    show B (A F.o) = A (B F.o) from DFunLike.congr_fun (hB A hA).eq F.o]

end QG.Scalar.Laboratory.Enlargement
