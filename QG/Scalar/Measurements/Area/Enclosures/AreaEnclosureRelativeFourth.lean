import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureVacuumFourth

/-! The relative fourth-root bound with the exact standard-form supplier. -/

noncomputable section

open Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private anti_inner from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum

variable {K : Hilbert} {hbar : ℝ}
set_option maxHeartbeats 1500000

/-- The relative polar supplier for the same spectrum that realizes the
closed adjoint-read form for `v`. Here `M` is the original algebra, and the
comparison state and relative graph are for its ordinary commutant. -/
def RelativeNaturalConePolar (M : Algebra K) (o v : K.E) (A : Spectrum K)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) : Prop :=
  ∃ η : K.E, J η = η ∧
    (∀ T ∈ commutant M, ⟪η,T η⟫_ℂ = ⟪v,T v⟫_ℂ) ∧
    ∀ T ∈ commutant M, Graph A.root (T o) (J (T.adjoint η))

/-- On the ordinary commutant core, the fourth-root estimate follows from
the exact relative polar supplier for the given positive spectrum. -/
theorem relativeFourth_le_of_standardPolar (M : Algebra K) (o v : K.E)
    (A : Spectrum K) (hA : A.nonnegative)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E) (hInv : Function.Involutive J)
    (hv : ‖v‖ = 1) (hPolar : RelativeNaturalConePolar M o v A J)
    {B : Op K} (hB : B ∈ commutant M) :
    ∃ q, Graph (A.mult commutantQuarterSymbol) (B o) q ∧
      ‖q‖ ^ 2 ≤ ‖B (J (B o))‖ := by
  obtain ⟨η,_,hState,hRoot⟩ := hPolar
  have hη : ‖η‖ = 1 := by
    have he := congrArg Complex.re (hState 1 (fun T _ => Commute.one_left T))
    change RCLike.re ⟪η,η⟫_ℂ = RCLike.re ⟪v,v⟫_ℂ at he
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ) (x := η),
      ← norm_sq_eq_re_inner (𝕜 := ℂ) (x := v)] at he
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he).trans hv
  have hr := hRoot B hB
  obtain ⟨q,hq⟩ := quarterGraph_of_root A hA hr
  refine ⟨q,hq,?_⟩
  rw [quarterNormSq_eq_rootPair A hq hr]
  have he : (⟪B o,J (B.adjoint η)⟫_ℂ).re = (⟪B (J (B o)),η⟫_ℂ).re := by
    have h := congrArg Complex.re (anti_inner J (J (B o)) (B.adjoint η))
    simpa only [hInv (B o),Complex.conj_re,ContinuousLinearMap.adjoint_inner_right] using h
  rw [he]
  exact (Complex.re_le_norm _).trans (by
    simpa only [hη,mul_one] using (norm_inner_le_norm (𝕜 := ℂ) (B (J (B o))) η))

open private screenAlgebra from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureVacuumTomita

/-- The full first inequality and last equality of the manuscript's
fourth-root line for the finite ordinary complementary Weyl core,
conditional only on the exact relative polar supplier after the vacuum
spectral and polar data have been constructed. -/
theorem commutant_relativeFourth_le_of_weylSum (F : Fock K hbar)
    (S : ClosedSubmodule ℝ dialScreen)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J₁ : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J₁.symm a))
    (D A : Spectrum K) (hD : D.nonnegative) (hA : A.nonnegative)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E)
    (hJ : ∀ v a : K.E, (v,a) ∈ commutantVacuumGraph F S ↔ Graph D.root v (J.symm a))
    (hExp : ∀ a : dialScreen, J (screenExp F a) = screenExp F (-J₁ a))
    (hInv : Function.Involutive J) (hVac : J F.o = F.o)
    (v : K.E) (hv : ‖v‖ = 1)
    (hRelative : RelativeNaturalConePolar (generated (screenWeylGenerators F S.toSubmodule))
      F.o v A J)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → dialScreen)
    (ha : ∀ i ∈ s, a i ∈ S.symplComp) :
    let B := ∑ i ∈ s, c i • screenCoherentWeyl F (a i)
    ∃ p q, Graph (A.mult commutantQuarterSymbol) (B F.o) p ∧
      Graph (D.mult commutantQuarterSymbol) (B.adjoint (B F.o)) q ∧
      ‖p‖ ^ 2 ≤ ‖q‖ := by
  classical
  intro B
  let M := screenAlgebra F S
  have hB : B ∈ commutant M := commutant_weylSum_mem F S s c a ha
  obtain ⟨p,hp,hpBd⟩ := relativeFourth_le_of_standardPolar M F.o v A hA J hInv hv hRelative hB
  obtain ⟨q,hq,hqEq⟩ :=
    commutantVacuum_fourth_of_weylSum F S KR J₁ hPolar D hD J hJ hExp hInv hVac s c a ha
  exact ⟨p,q,hp,hq,hpBd.trans_eq hqEq⟩

/-- The finite relative quarter comparison in the Weyl operator span,
in the form consumed by the physical amplified graph-core argument. -/
theorem commutant_relativeFourth_le_of_weylSpan (F : Fock K hbar)
    (S : ClosedSubmodule ℝ dialScreen)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (J₁ : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J₁.symm a))
    (D A : Spectrum K) (hD : D.nonnegative) (hA : A.nonnegative)
    (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E)
    (hJ : ∀ v a : K.E, (v,a) ∈ commutantVacuumGraph F S ↔ Graph D.root v (J.symm a))
    (hExp : ∀ a : dialScreen, J (screenExp F a) = screenExp F (-J₁ a))
    (hInv : Function.Involutive J) (hVac : J F.o = F.o)
    (v : K.E) (hv : ‖v‖ = 1)
    (hRelative : RelativeNaturalConePolar (generated (screenWeylGenerators F S.toSubmodule))
      F.o v A J)
    (B : Op K)
    (hB : B ∈ Submodule.span ℂ (range fun a : S.symplComp => screenCoherentWeyl F a))
    (q : K.E) (hq : Graph (D.mult commutantQuarterSymbol) (B.adjoint (B F.o)) q) :
    ∃ p, Graph (A.mult commutantQuarterSymbol) (B F.o) p ∧ ‖p‖ ^ 2 ≤ ‖q‖ := by
  obtain ⟨f,hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hB
  let a : S.symplComp → dialScreen := Subtype.val
  have he : (∑ i ∈ f.support, f i • screenCoherentWeyl F (a i)) = B := hf
  have ha : ∀ i ∈ f.support, a i ∈ S.symplComp := fun i _ => i.property
  obtain ⟨p,r,hp,hr,hpBd⟩ :=
    commutant_relativeFourth_le_of_weylSum F S KR J₁ hPolar D A hD hA J hJ hExp hInv hVac
      v hv hRelative f.support f a ha
  rw [he] at hp hr
  exact ⟨p,hp,(graphUnique hr hq) ▸ hpBd⟩

end QG.Scalar.Laboratory.Enlargement
