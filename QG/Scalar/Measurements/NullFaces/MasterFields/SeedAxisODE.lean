import QG.Scalar.Fields.Reconstruction.StrongSourceODE

/-! Affine transport on the open observer slab. -/

noncomputable section

open Filter Set QG.Scalar.Fields
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem seedAxis_affineCompact (A : ℝ → E →L[ℝ] E) (f : ℝ → E) {a b : ℝ}
    (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b)) (u : E) :
    ∃ v : ℝ → E, v a = u ∧ ∀ t ∈ Icc a b, HasDerivAt v (A t (v t) + f t) t := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let C : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  let B : ℝ≥0 := ⟨max N 0, le_max_right _ _⟩
  let p := projIcc a b hab
  have hAc : Continuous (fun t => A (p t)) :=
    (continuousOn_iff_continuous_domRestrict.mp hA).comp continuous_projIcc
  have hfc : Continuous (fun t => f (p t)) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hOp (x : E) : Continuous (fun t => A (p t) x) := hAc.clm_apply continuous_const
  obtain ⟨v,hv,hv',_⟩ := boundedLinearODE_on_Icc (fun t => A (p t)) (fun t => f (p t)) hab u C B hOp hfc
    (fun t => (hM _ (p t).property).trans (le_max_left _ _))
    (fun t => (hN _ (p t).property).trans (le_max_left _ _))
  refine ⟨v,hv,fun t ht => ?_⟩
  simpa only [p,projIcc_of_mem hab ht] using hv' t ht

omit [CompleteSpace E] in
private theorem seedAxis_affineLip (A : ℝ → E →L[ℝ] E) (f : ℝ → E) {a b : ℝ}
    (hA : ContinuousOn A (Icc a b)) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith C (fun x => A t x + f t) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  refine ⟨⟨max M 0,le_max_right _ _⟩,fun t ht => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_add_right,dist_eq_norm,← map_sub,dist_eq_norm]
  exact ((A t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left _ _)) (norm_nonneg _))

private theorem seedAxis_affineCentered (A : ℝ → E →L[ℝ] E) (f : ℝ → E) {d : ℝ}
    (hd : 0 ≤ d) (hA : ContinuousOn A (Icc (-d) d)) (hf : ContinuousOn f (Icc (-d) d)) (u : E) :
    ∃ v : ℝ → E, v 0 = u ∧ ∀ t ∈ Icc (-d) d, HasDerivAt v (A t (v t) + f t) t := by
  have hNeg : MapsTo (fun t : ℝ => -t) (Icc 0 d) (Icc (-d) d) := fun t ht =>
    ⟨neg_le_neg ht.2,(neg_nonpos.mpr ht.1).trans hd⟩
  obtain ⟨w,hw,hw'⟩ := seedAxis_affineCompact (fun t => -A (-t)) (fun t => -f (-t)) hd
    ((hA.comp continuousOn_neg hNeg).neg) ((hf.comp continuousOn_neg hNeg).neg) u
  let z : ℝ → E := w ∘ Neg.neg
  have hz (t : ℝ) (ht : t ∈ Icc (-d) 0) : HasDerivAt z (A t (z t) + f t) t := by
    have hnt : -t ∈ Icc 0 d := ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩
    simpa only [z,Function.comp_apply,neg_neg,neg_apply,neg_add,neg_smul,one_smul] using
      (hw' (-t) hnt).scomp t (hasDerivAt_neg' t)
  obtain ⟨v,hv,hv'⟩ := seedAxis_affineCompact A f ((neg_nonpos.mpr hd).trans hd) hA hf (z (-d))
  obtain ⟨C,hC⟩ := seedAxis_affineLip A f (hA.mono (Icc_subset_Icc_right hd))
  have hV (t : ℝ) (ht : t ∈ Icc (-d) 0) : HasDerivAt v (A t (v t) + f t) t :=
    hv' t (Icc_subset_Icc_right hd ht)
  have hEq := ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (fun t ht => (hC t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (HasDerivAt.continuousOn hV) (fun t ht => (hV t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (HasDerivAt.continuousOn hz)
    (fun t ht => (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _) hv
  exact ⟨v,(hEq ⟨neg_nonpos.mpr hd,le_rfl⟩).trans (by simpa only [z,Function.comp_apply,neg_zero] using hw),hv'⟩

/-- Solve affine transport from date zero over the entire open slab, with
all finite smoothness orders on the slab. -/
theorem seedAxis_affineTransport (A : ℝ → E →L[ℝ] E) (f : ℝ → E) {τ : ℝ} (hτ : 0 < τ)
    (hA : ∀ n : ℕ, ContDiffOn ℝ n A (Ioo (-τ) τ))
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Ioo (-τ) τ)) (u : E) :
    ∃ v : ℝ → E, v 0 = u ∧ (∀ n : ℕ, ContDiffOn ℝ n v (Ioo (-τ) τ)) ∧
      ∀ t ∈ Ioo (-τ) τ, HasDerivAt v (A t (v t) + f t) t := by
  let I := Ioo (-τ) τ
  let R := Ioo 0 τ
  have hSub (d : R) : Icc (-d.val) d.val ⊆ I := fun _ ht =>
    ⟨(neg_lt_neg d.property.2).trans_le ht.1,ht.2.trans_lt d.property.2⟩
  have hLocal (d : R) :
      ∃ v : ℝ → E, v 0 = u ∧ ∀ t ∈ Icc (-d.val) d.val, HasDerivAt v (A t (v t) + f t) t :=
    seedAxis_affineCentered A f d.property.1.le ((hA 0).continuousOn.mono (hSub d))
      ((hf 0).continuousOn.mono (hSub d)) u
  choose v hv hv' using hLocal
  have hAgree (d e : R) {t : ℝ} (hd : |t| < d.val) (he : |t| < e.val) : v d t = v e t := by
    let m := min d.val e.val
    have hm : 0 < m := lt_min d.property.1 e.property.1
    have hdm : Icc (-m) m ⊆ Icc (-d.val) d.val := Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have hem : Icc (-m) m ⊆ Icc (-e.val) e.val := Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    obtain ⟨C,hC⟩ := seedAxis_affineLip A f ((hA 0).continuousOn.mono (hdm.trans (hSub d)))
    have heq := ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun t ht => (hC t (Ioo_subset_Icc_self ht)).lipschitzOnWith)
      (show (0 : ℝ) ∈ Ioo (-m) m from ⟨neg_lt_zero.mpr hm,hm⟩)
      (fun t ht => ⟨hv' d t (hdm (Ioo_subset_Icc_self ht)),mem_univ _⟩)
      (fun t ht => ⟨hv' e t (hem (Ioo_subset_Icc_self ht)),mem_univ _⟩)
      ((hv d).trans (hv e).symm)
    exact heq (abs_lt.mp (lt_min hd he))
  have hAbs (t : ℝ) (ht : t ∈ I) : |t| < τ := abs_lt.mpr ht
  let radius (t : ℝ) (ht : t ∈ I) : R :=
    ⟨(|t|+τ)/2, by constructor <;> linarith [abs_nonneg t,hAbs t ht]⟩
  have hRadius (t : ℝ) (ht : t ∈ I) : |t| < (radius t ht).val := by
    dsimp only [radius]
    linarith [hAbs t ht]
  let V (t : ℝ) : E := if ht : t ∈ I then v (radius t ht) t else 0
  have h0 : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hτ,hτ⟩
  have hV₀ : V 0 = u := by simp only [V,dite_eq_left h0,hv]
  have hV' (t : ℝ) (ht : t ∈ I) : HasDerivAt V (A t (V t) + f t) t := by
    let d := radius t ht
    have hNear : ∀ᶠ s in 𝓝 t, s ∈ Ioo (-d.val) d.val :=
      isOpen_Ioo.mem_nhds (abs_lt.mp (hRadius t ht))
    have he : v d =ᶠ[𝓝 t] V := by
      filter_upwards [hNear] with s hs
      have hsI : s ∈ I := hSub d (Ioo_subset_Icc_self hs)
      simp only [V,dite_eq_left hsI]
      exact hAgree d (radius s hsI) (abs_lt.mpr hs) (hRadius s hsI)
    have hDer := (hv' d t (Ioo_subset_Icc_self (abs_lt.mp (hRadius t ht)))).congr_of_eventuallyEq he.symm
    rwa [he.eq_of_nhds] at hDer
  refine ⟨V,hV₀,?_,hV'⟩
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact HasDerivAt.continuousOn hV'
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen (show IsOpen I from isOpen_Ioo)]
    exact ⟨fun t ht => (hV' t ht).differentiableAt.differentiableWithinAt,by simp,
      (((hA n).clm_apply ih).add (hf n)).congr (fun t ht => (hV' t ht).deriv)⟩

end QG.Scalar.Laboratory
