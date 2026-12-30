import QG.Witness.Apparatus
import QG.ScalarModel.Transport

/-! A physical split for any two systems. The two coordinate descriptions
are related by a unitary on the whole tensor product. -/

noncomputable section
open Filter
open scoped InnerProductSpace ENNReal Classical
namespace QG.Witness
open ScalarModel Recognition

variable {H K L : Hilbert} {ι κ : Type}

def tensorVector (b : HilbertBasis ι ℂ K.E) (x : H.E) (y : K.E) : Idle H ι :=
  ⟨fun i => ⟪b i,y⟫_ℂ • x, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
    (by simpa [norm_smul, mul_pow] using (basisSquares b y).summable.mul_right (‖x‖ ^ 2))⟩

theorem tensorInner (b : HilbertBasis ι ℂ K.E) (x z : H.E) (y w : K.E) :
    ⟪tensorVector b x y, tensorVector b z w⟫_ℂ = ⟪x,z⟫_ℂ * ⟪y,w⟫_ℂ := by
  apply (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
  apply ((b.hasSum_inner_mul_inner y w).mul_left ⟪x,z⟫_ℂ).congr_fun
  intro i
  change ⟪⟪b i,y⟫_ℂ • x,⟪b i,w⟫_ℂ • z⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

theorem tensorTotal (H : Hilbert) (b : HilbertBasis ι ℂ K.E) :
    Total (fun p : H.E × K.E => tensorVector b p.1 p.2) := by
  apply (totalSpan _).mpr
  intro v
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
    (.of_forall fun s => Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_)
  refine ⟨(v i,b i),lp.ext ?_⟩
  funext j
  change ⟪b j,b i⟫_ℂ • (v i) = _
  rw [orthonormal_iff_ite.mp b.orthonormal,lp.single_apply]
  by_cases h : j = i <;> simp [h]

theorem flipExists (a : HilbertBasis κ ℂ H.E) (b : HilbertBasis ι ℂ K.E) :
    ∃ U : Idle H ι ≃ₗᵢ[ℂ] Idle K κ, ∀ x y,
      U (tensorVector b x y) = tensorVector a y x := by
  have hf : Total (fun p : H.E × K.E => tensorVector a p.2 p.1) := by
    apply (totalSpan _).mpr
    have he : Set.range (fun p : H.E × K.E => tensorVector a p.2 p.1) =
        Set.range (fun p : K.E × H.E => tensorVector a p.1 p.2) := by
      ext v
      exact ⟨fun ⟨p,hp⟩ => ⟨p.swap,hp⟩,fun ⟨p,hp⟩ => ⟨p.swap,hp⟩⟩
    rw [he]
    exact (totalSpan _).mp (tensorTotal K a)
  obtain ⟨U,hu⟩ := totalEquiv (tensorTotal H b) hf (Matrix.ext (fun p q => by
    rw [Matrix.gram_apply,Matrix.gram_apply,tensorInner,tensorInner,mul_comm]))
  exact ⟨U,fun x y => hu (x,y)⟩

variable [Countable ι]

/-- Test on the first leg after expressing the second leg in a countable basis. -/
def firstChannel (U : Unitary L (joint H ι)) : Channel L H where
  toOperation := dilation U.toLinearIsometry.toContinuousLinearMap
    U.toLinearIsometry.norm_toContinuousLinearMap_le
  total := by
    apply ContinuousLinearMap.ext
    intro x
    change U.toLinearIsometry.toContinuousLinearMap.adjoint (amplify ι (1 : Op H) (U x)) = x
    rw [show amplify ι (1 : Op H) (U x) = U x from lp.ext (funext fun _ => rfl)]
    exact adjointIso U.toLinearIsometry x

theorem firstChannelApply (U : Unitary L (joint H ι)) (T : Op H) (x : L.E) :
    (firstChannel U).pull T x = U.symm (amplify ι T (U x)) := by
  have he : U.toLinearIsometry.toContinuousLinearMap.adjoint =
      U.symm.toLinearIsometry.toContinuousLinearMap := U.adjoint_eq_symm
  change U.toLinearIsometry.toContinuousLinearMap.adjoint _ = _
  rw [he]
  rfl

theorem hasSplit (H K : Hilbert) : ∃ L, Nonempty (Split H K L) := by
  obtain ⟨κ,a,_⟩ := exists_hilbertBasis ℂ H.E
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ K.E
  let _ := Registration.countableBasisIndex a
  let _ := Registration.countableBasisIndex b
  obtain ⟨U,hu⟩ := flipExists a b
  let V : Unitary (joint H ι) (joint K κ) := U
  let I : Unitary (joint H ι) (joint H ι) := LinearIsometryEquiv.refl ℂ _
  refine ⟨joint H ι,⟨tensorVector b,fun x y z w => tensorInner b x z y w,?_,
    firstChannel I,firstChannel V,?_,?_⟩⟩
  · have h := (totalSpan _).mp (tensorTotal H b)
    apply h.mono
    apply Submodule.span_mono
    rintro _ ⟨p,rfl⟩
    exact ⟨p.1,p.2,rfl⟩
  · intro T x y
    rw [firstChannelApply]
    exact lp.ext (funext fun i => map_smul T ⟪b i,y⟫_ℂ x)
  · intro T x y
    rw [firstChannelApply, V.symm_apply_eq]
    change amplify κ T (U (tensorVector b x y)) = U (tensorVector b x (T y))
    rw [hu,hu]
    exact lp.ext (funext fun j => map_smul T ⟪a j,x⟫_ℂ y)

theorem independentState (J : Split H K L) (ρ : State H) (σ : State K) :
    ∃ τ, productState J ρ σ τ := by
  obtain ⟨τ,hτ⟩ := channelState (partialExpectation J σ) ρ
  refine ⟨τ,fun A B => ?_⟩
  rw [← hτ,(blankFresh J σ).2,readScale,mul_comm]

theorem independent (H : Hilbert) : Transport.independent H := by
  intro K ρ σ
  obtain ⟨L,⟨J⟩⟩ := hasSplit H K
  obtain ⟨τ,h⟩ := independentState J ρ σ
  refine ⟨L,J,τ,h,fun A B => ?_⟩
  have he {F : Hilbert} (M : Operation F F) (r : State F) :
      r.read (M.pull 1) = (M.probability r : ℂ) := by
    obtain ⟨v,hs,_,hv⟩ := operationMass M r
    rw [hv]
    simpa only [one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using
      (Complex.hasSum_ofReal.mpr hs).tsum_eq
  rw [h, he, he, ← Complex.ofReal_mul, Complex.ofReal_re]

end QG.Witness
