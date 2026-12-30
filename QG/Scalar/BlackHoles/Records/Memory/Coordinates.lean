import QG.Scalar.BlackHoles.Records.Memory.Decoded
import QG.Scalar.BlackHoles.Records.Memory.Occupied

/-! Moving full-algebra readout tests from digit coordinates to the installed carrier. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness Recognition Canonical.BodyLaunch

variable {H K L M : Hilbert}

theorem ErrorLE_input {Φ Ψ : Pull K L} {δ : ℝ} (V : Iso H K)
    (he : ErrorLE Φ Ψ δ) : ErrorLE (isometry V ∘ Φ) (isometry V ∘ Ψ) δ := by
  obtain ⟨A,B,hab,hd⟩ := he
  refine ⟨process A V,process B V,fun T =>
    ⟨congrArg (isometry V) (hab T).1,congrArg (isometry V) (hab T).2⟩,?_⟩
  apply Real.sSup_le _ ((completeError_nonneg _ _ _).trans hd)
  rintro _ ⟨R,hR,ρ,_,_,_,σ,τ,hσ,hτ,rfl⟩
  let : Countable R := hR
  obtain ⟨r,hr⟩ := marginalExists (includeDensity V ρ)
  refine (le_completeError (A := A) (B := B) (Set.mem_univ r) hr ?_ ?_).trans hd
  · intro i j T
    rw [includeBlocks]
    exact hσ i j T
  · intro i j T
    rw [includeBlocks]
    exact hτ i j T

theorem unitary_cancel (U : Unitary H K) (T : Op K) :
    isometry U.symm.toLinearIsometry (isometry U.toLinearIsometry T) = T := by
  apply operatorDiag
  intro x
  change ⟪x,sandwich U.symm.toLinearIsometry.toContinuousLinearMap
    (sandwich U.toLinearIsometry.toContinuousLinearMap T) x⟫_ℂ = _
  rw [sandwichEntry,sandwichEntry]
  change ⟪U (U.symm x),T (U (U.symm x))⟫_ℂ = _
  rw [U.apply_symm_apply]

def reindexLeft (J : Split H L M) (U : Unitary H K) : Split K L M where
  pair x y := J.pair (U.symm x) y
  inner x y z w := by rw [J.inner, U.symm.inner_map_map]
  full := by
    apply J.full.mono
    apply Submodule.span_mono
    rintro _ ⟨x,y,rfl⟩
    exact ⟨U x,y,by rw [U.symm_apply_apply]⟩
  left := postChannel J.left (inclusionChannel U.toLinearIsometry)
  right := J.right
  first T x y := by
    rw [postChannel_pull,inclusion_pull,J.first]
    congr 1
    change U.toLinearIsometry.toContinuousLinearMap.adjoint (T (U (U.symm x))) = U.symm (T x)
    rw [U.apply_symm_apply]
    exact DFunLike.congr_fun U.adjoint_eq_symm _
  second T x y := J.second T _ _

variable {A : Channel Qubit H} {C : Channel Qubit K} {δ ε p : ℝ}

theorem relabel_reference (U : Unitary H K)
    (he : ∀ T, C.pull T = A.pull (isometry U.toLinearIsometry T))
    (h : Page.withReference A.pull p ε) : Page.withReference C.pull p ε := by
  obtain ⟨Y,Z,J,D,ρ,Λ,σ,m,hρ,hΛ,hσ,hm,hd⟩ := h
  refine ⟨Y,Z,J,reindexLeft D U,ρ,Λ,σ,m,hρ,
    ⟨⟨C,fun _ => rfl⟩,hΛ.2.1,hΛ.2.2.1,?_⟩,hσ,?_,hd⟩
  · intro T X
    change Λ.pull ((postChannel D.left (inclusionChannel U.toLinearIsometry)).pull T *
      D.right.pull X) = _
    rw [postChannel_pull,inclusion_pull,hΛ.2.2.2,he]
  · obtain ⟨a,b,x,y,z,ha,hb,hx,hy,hz,heq⟩ := hm
    obtain ⟨a',ha'⟩ := channelState (inclusionChannel U.toLinearIsometry) a
    have hr : Reduced (isometry U.toLinearIsometry) a a' := fun T => by rw [← ha',inclusion_pull]
    exact ⟨a',b,x,y,z,fun T => (ha' T).symm.trans (ha _),hb,
      (EntropyRead_isometry _ hr _).mpr hx,hy,hz,heq⟩

theorem relabel_decode (U : Unitary H K)
    (he : ∀ T, A.pull T = C.pull (isometry U.symm.toLinearIsometry T))
    (h : CanDecode A.pull δ) : CanDecode C.pull δ := by
  obtain ⟨_,D,hd⟩ := h
  let D' := postChannel (inclusionChannel U.symm.toLinearIsometry) D
  have eq : A.pull ∘ D.pull = C.pull ∘ D'.pull := by
    funext T
    simp only [D',Function.comp_apply,postChannel_pull,inclusion_pull,he]
  exact ⟨⟨C,fun _ => rfl⟩,D',eq ▸ hd⟩

theorem relabel_private (U : Unitary H K)
    (he : ∀ T, C.pull T = A.pull (isometry U.toLinearIsometry T))
    (h : PrivateLE A.pull δ) : PrivateLE C.pull δ := by
  obtain ⟨B,hb,hd⟩ := h
  have heq : A = B := channel_eq_of_pull_eq hb
  subst B
  let E := inclusionChannel U.toLinearIsometry
  have hC : C = postChannel A E := channel_eq_of_pull_eq fun T =>
    (he T).trans (congrArg A.pull (inclusion_pull _ T).symm)
  refine ⟨C,fun _ => rfl,le_trans ?_ hd⟩
  rw [hC]
  have hn : {v | ∃ τ D, Replacement D τ ∧ v = completeError A D Set.univ}.Nonempty := by
    obtain ⟨τ,_⟩ := channelState A (stateAt (0 : Fin 2))
    exact ⟨_,τ,_,prepareReplacement _ τ,rfl⟩
  apply le_csInf hn
  rintro _ ⟨τ,D,hD,rfl⟩
  obtain ⟨σ,hσ⟩ := channelState E τ
  have hrep : Replacement (postChannel D E) σ := by
    intro T
    rw [postChannel_pull,hD,hσ]
  refine le_trans (csInf_le ?_ ⟨σ,_,hrep,rfl⟩) (completeError_post A D E Set.univ)
  refine ⟨0,?_⟩
  rintro _ ⟨_,F,_,rfl⟩
  exact completeError_nonneg _ F _

theorem relabel_peak (U : Unitary H K)
    (he : ∀ T, C.pull T = A.pull (isometry U.toLinearIsometry T))
    (h : Page.peakRead A.pull p ε) : Page.peakRead C.pull p ε := by
  have ha (T : Op H) : A.pull T = C.pull (isometry U.symm.toLinearIsometry T) := by
    rw [he]
    exact congrArg A.pull (unitary_cancel U.symm T).symm
  have hb : bellChance C.pull Set.univ = bellChance A.pull Set.univ := by
    unfold bellChance
    congr 1
    ext x
    constructor
    · rintro ⟨D,Q,_,hQ,hv⟩
      refine ⟨postChannel (inclusionChannel U.toLinearIsometry) D,Q,fun _ => Set.mem_univ _,
        fun T => ?_,hv⟩
      rw [postChannel_pull,inclusion_pull,hQ,he]
    · rintro ⟨D,Q,_,hQ,hv⟩
      refine ⟨postChannel (inclusionChannel U.symm.toLinearIsometry) D,Q,fun _ => Set.mem_univ _,
        fun T => ?_,hv⟩
      rw [postChannel_pull,inclusion_pull,hQ,ha]
  have hd : bestError C.pull Set.univ = bestError A.pull Set.univ := by
    unfold bestError
    congr 1
    ext x
    constructor
    · rintro ⟨hx,hC,D,_,hD⟩
      obtain ⟨hA,E,hE⟩ := relabel_decode U.symm he ⟨hC,D,hD⟩
      exact ⟨hx,hA,E,fun _ => Set.mem_univ _,hE⟩
    · rintro ⟨hx,hA,D,_,hD⟩
      obtain ⟨hC,E,hE⟩ := relabel_decode U ha ⟨hA,D,hD⟩
      exact ⟨hx,hC,E,fun _ => Set.mem_univ _,hE⟩
  rw [Page.peakRead,hb,hd]
  exact ⟨h.1,h.2.1,relabel_reference U he h.2.2⟩

end QG.Scalar.Records
