import QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra

/-! Each physical displacement has an in-span representative on a finite nondegenerate frame. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open private adjoint_commute_left from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics} {S : Set Species}

private theorem intervalSpan_matchingPair (B : FlatInverse e H I)
    (V : Submodule ℝ Profile) [Module.Finite ℝ V]
    (hV : ∀ Y ∈ V, smoothList Y I.range ∧ chosen S Y ∧
      ((∀ Z ∈ V, (pairAmp (B.test Y) (B.test Z)).im = 0) → Y = 0))
    (Y : Profile) (hY : smoothList Y I.range) (hYS : chosen S Y) :
    ∃ Z ∈ V, ∀ A ∈ V,
      (pairAmp (B.test Y) (B.test A)).im = (pairAmp (B.test Z) (B.test A)).im := by
  let j : V →ₗ[ℝ] intervalProfiles I S :=
    V.subtype.codRestrict _ (fun v => ⟨(hV v v.property).1, (hV v v.property).2.1⟩)
  let σ : LinearMap.BilinForm ℝ V := (intervalForm (S := S) B).compl₁₂ j j
  have hLeft (v : V) (hv : ∀ u : V, σ v u = 0) : v = 0 := by
    apply Subtype.ext
    refine (hV v v.property).2.2 fun A hA => ?_
    exact (intervalForm_apply B (j v) (j ⟨A, hA⟩)).symm.trans (hv ⟨A, hA⟩)
  have ha : σ.IsAlt := fun v => intervalForm_alt B (j v)
  have hn : σ.Nondegenerate := ⟨hLeft, fun v hv => hLeft v fun u => ha.isRefl _ _ (hv u)⟩
  let Y₀ : intervalProfiles I S := ⟨Y, hY, hYS⟩
  let ℓ : Module.Dual ℝ V := (intervalForm B Y₀).comp j
  let Z : V := (σ.toDual hn).symm ℓ
  refine ⟨Z, Z.property, fun A hA => ?_⟩
  have he : σ Z ⟨A, hA⟩ = ℓ ⟨A, hA⟩ :=
    LinearMap.BilinForm.apply_toDual_symm_apply ℓ ⟨A, hA⟩
  exact (intervalForm_apply B Y₀ (j ⟨A, hA⟩)).symm.trans
    (he.symm.trans (intervalForm_apply B (j Z) (j ⟨A, hA⟩)))

/-- On the entire algebra of a finite nondegenerate profile span, the displaced
physical ground has the same readings as a displacement from inside that span. -/
theorem intervalSpan_displaced_read (w : Field x) (B : FlatInverse e H I)
    (V : Submodule ℝ Profile) (hFin : Module.Finite ℝ V)
    (hV : ∀ Y ∈ V, smoothList Y I.range ∧ chosen S Y ∧
      ((∀ Z ∈ V, (pairAmp (B.test Y) (B.test Z)).im = 0) → Y = 0))
    {L : ℝ} (hL : 0 < L) (Y : Profile) (hY : smoothList Y I.range) (hYS : chosen S Y) :
    ∃ Z ∈ V, ∀ T ∈ generated (intervalSpanReads w B L V),
      ev (intervalRead w B L Y x.o) T = ev (intervalRead w B L Z x.o) T := by
  let := hFin
  obtain ⟨Z, hZ, hPair⟩ := intervalSpan_matchingPair B V hV Y hY hYS
  let f := dilate L (B.test Y)
  let g := dilate L (B.test Z)
  let r := f - g
  have hf : Amplitude f := dilate_valid hL (B.finite Y hY).1
  have hg : Amplitude g := dilate_valid hL (B.finite Z (hV Z hZ).1).1
  have hr : Amplitude r := amplitude_sub hf hg
  have hComm (A : Profile) (hA : A ∈ V) :
      Commute (unitaryOp (w.W r)) (intervalRead w B L A) := by
    let a := dilate L (B.test A)
    have ha : Amplitude a := dilate_valid hL (B.finite A (hV A hA).1).1
    apply fixed_mark_commute w hr ha
    have hEq : pairAmp r a = pairAmp f a - pairAmp g a := by
      rw [← ampLp_inner hr ha, ampLp_sub hf hg, inner_sub_left, ampLp_inner hf ha, ampLp_inner hg ha]
    rw [hEq, Complex.sub_im, dilate_pair hL, dilate_pair hL, hPair A hA, sub_self]
  have hCent : unitaryOp (w.W r) ∈ commutant (intervalSpanReads w B L V ∪
      (fun A : Op x.H => A.adjoint) '' intervalSpanReads w B L V) := by
    rintro _ (⟨A, hA, rfl⟩ | ⟨_, ⟨A, hA, rfl⟩, rfl⟩)
    · exact hComm A hA
    · exact (adjoint_commute_left _ _ (hComm A hA).symm).symm
  have hW := fixed_mark_weyl w hr hg x.o
  rw [show r + g = f from sub_add_cancel f g] at hW
  have hPhase : ‖ordinaryPhase r g‖ = 1 := by
    unfold ordinaryPhase
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  refine ⟨Z, hZ, fun T hT => ?_⟩
  let v := w.W g x.o
  have hc := DFunLike.congr_fun (hT _ hCent).eq v
  change T (w.W r v) = w.W r (T v) at hc
  change ev (w.W f x.o) T = ev v T
  have h1 : ev (w.W r v) T = ev v T := by
    unfold ev
    rw [hc, (w.W r).inner_map_map]
  rw [show w.W r v = ordinaryPhase r g • w.W f x.o from hW, ev, map_smul, inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_mul', hPhase,
    Complex.ofReal_one, one_pow, one_mul] at h1
  exact h1

end QG.Scalar.Laboratory
