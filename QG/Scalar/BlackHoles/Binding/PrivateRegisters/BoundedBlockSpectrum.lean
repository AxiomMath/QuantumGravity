import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import QG.Spectral.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! A bounded self-adjoint Hilbert-space operator has a canonical spectral resolution,
obtained from continuous calculus and Riesz measures. -/

noncomputable section
open QG.ScalarModel QG.Recognition QG.Spectral MeasureTheory
open scoped Classical CompactlySupported InnerProductSpace CStarAlgebra ENNReal

namespace QG.Scalar.Binding.BoundedBlockSpectrum

section ContinuousLaws

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Hilbert}

private theorem continuous_bb (f : C(X, ℂ)) : IsBoundedBorel f :=
  ⟨f.continuous.measurable, ‖f‖, f.norm_coe_le_norm⟩

/-- Continuous functions form a total family in each finite scalar L² space
on a compact metric Borel space. -/
def continuousTests : TestsL2 X C(X, ℂ) where
  val := fun f => f
  bb := continuous_bb
  total μ := by
    rw [totalSpan]
    refine (ContinuousMap.toLp_denseRange ℂ μ (p := 2) ℂ (by norm_num)).mono ?_
    rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    refine ⟨f, ?_⟩
    change sqRep μ (f : X → ℂ) = (ContinuousMap.toLp 2 μ ℂ) f
    rw [sqRepEq (f.memLp (p := 2) μ ℂ)]
    rfl
  unit := 1
  one := rfl
  prod := (· * ·)
  mul _ _ := rfl
  adj := star
  star_eq _ := rfl

variable (φ : C(X, ℂ) →⋆ₐ[ℂ] Op H)

/-- A continuous star calculus gives the continuous test operators. -/
def continuousAction : Action (continuousTests (X := X)) H where
  U := φ
  unit := map_one φ
  mul := map_mul φ
  adj := map_star φ

private def diagonal (v : H.E) : C(X, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ⟪v, φ f v⟫_ℂ
  map_add' f g := by rw [map_add, add_apply, inner_add_right]
  map_smul' z f := by rw [map_smul, smul_apply, inner_smul_right]; rfl

private def embedReal : C_c(X, ℝ) →ₗ[ℝ] C(X, ℂ) where
  toFun f := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_add' f g := by ext x; exact Complex.ofReal_add (f x) (g x)
  map_smul' r f := by ext x; exact Complex.ofReal_mul r (f x)

private def realDiagonal (v : H.E) : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (((diagonal φ v).restrictScalars ℝ).comp embedReal)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem realDiagonal_nonneg (v : H.E) (f : C_c(X, ℝ)) (hf : 0 ≤ f) :
    0 ≤ realDiagonal φ v f := by
  let g : C(X, ℂ) := ⟨fun x => (Real.sqrt (f x) : ℂ), Complex.continuous_ofReal.comp f.continuous.sqrt⟩
  have he : embedReal f = star g * g := by
    ext x
    change (f x : ℂ) = star (Real.sqrt (f x) : ℂ) * (Real.sqrt (f x) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hf x)]
  change 0 ≤ (⟪v, φ (embedReal f) v⟫_ℂ).re
  rw [he, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
  change 0 ≤ (⟪v, (φ g).adjoint (φ g v)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

private def rieszFunctional (v : H.E) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := realDiagonal φ v
  monotone' := by
    intro f g hfg
    change realDiagonal φ v f ≤ realDiagonal φ v g
    rw [← sub_nonneg, ← map_sub]
    exact realDiagonal_nonneg φ v _ (sub_nonneg.mpr hfg)

/-- The positive Riesz measure of the diagonal continuous calculus at a vector. -/
def continuousLaw (v : H.E) : Measure X := RealRMK.rieszMeasure (rieszFunctional φ v)

instance finite_continuousLaw (v : H.E) : IsFiniteMeasure (continuousLaw φ v) := by
  unfold continuousLaw
  infer_instance

private theorem continuousLaw_real (v : H.E) (f : C_c(X, ℝ)) :
    ⟪v, φ (embedReal f) v⟫_ℂ = ∫ t, embedReal f t ∂continuousLaw φ v := by
  have hself : IsSelfAdjoint (φ (embedReal f)) := by
    rw [isSelfAdjoint_iff, ← map_star]
    congr 1
    ext x
    exact Complex.conj_ofReal (f x)
  change ⟪v, φ (embedReal f) v⟫_ℂ = ∫ t, (f t : ℂ) ∂continuousLaw φ v
  rw [integral_complex_ofReal, continuousLaw, RealRMK.integral_rieszMeasure]
  exact (hself.isSymmetric.coe_re_inner_self_apply v).symm

/-- The scalar law represents every complex continuous diagonal test. -/
theorem continuousLaw_integral (v : H.E) (f : C(X, ℂ)) :
    ⟪v, φ f v⟫_ℂ = ∫ t, f t ∂continuousLaw φ v := by
  let fr : C_c(X, ℝ) := ⟨⟨fun t => (f t).re, Complex.continuous_re.comp f.continuous⟩,
    HasCompactSupport.of_compactSpace _⟩
  let fi : C_c(X, ℝ) := ⟨⟨fun t => (f t).im, Complex.continuous_im.comp f.continuous⟩,
    HasCompactSupport.of_compactSpace _⟩
  have hsplit : f = embedReal fr + Complex.I • embedReal fi := by
    ext t
    change f t = ((f t).re : ℂ) + Complex.I * ((f t).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hsplit, map_add, map_smul, add_apply, smul_apply, inner_add_right, inner_smul_right,
    continuousLaw_real φ v fr, continuousLaw_real φ v fi]
  change (∫ t, embedReal fr t ∂continuousLaw φ v) + Complex.I * (∫ t, embedReal fi t ∂continuousLaw φ v) =
    ∫ t, (embedReal fr t + Complex.I • embedReal fi t) ∂continuousLaw φ v
  have hi : Integrable (fun t => Complex.I • embedReal fi t) (continuousLaw φ v) :=
    bbInt _ (bbSmul _ (continuous_bb (embedReal fi)))
  rw [integral_add (bbInt _ (continuous_bb (embedReal fr))) hi, integral_smul]
  rfl

/-- The total spectral mass of the vector is its squared norm. -/
theorem continuousLaw_mass (v : H.E) : (continuousLaw φ v).real Set.univ = ‖v‖ ^ 2 := by
  have h := continuousLaw_integral φ v (1 : C(X, ℂ))
  simp only [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, ContinuousMap.one_apply,
    integral_const] at h
  simpa [← Complex.ofReal_pow] using (congrArg Complex.re h).symm

private theorem continuousSpectrum_exists : ∃ S : Spectral H X,
    (∀ v, S.law v = continuousLaw φ v) ∧ ∀ f : C(X, ℂ), S.bounded f = φ f := by
  have ht : Total (id : H.E → H.E) := by
    rw [totalSpan, Set.range_id, Submodule.span_univ, Submodule.top_coe]
    exact dense_univ
  have h (v : H.E) : Represents (continuousAction φ) v (continuousLaw φ v) :=
    ⟨inferInstance, continuousLaw_integral φ v⟩
  exact spectralOfLaws ht h

/-- The resolution of the continuous calculus on its compact label space. -/
def continuousSpectrum : Spectral H X := (continuousSpectrum_exists φ).choose

theorem continuousSpectrum_law (v : H.E) : (continuousSpectrum φ).law v = continuousLaw φ v :=
  (continuousSpectrum_exists φ).choose_spec.1 v

theorem continuousSpectrum_bounded (f : C(X, ℂ)) : (continuousSpectrum φ).bounded f = φ f :=
  (continuousSpectrum_exists φ).choose_spec.2 f

/-- A self-adjoint involution commuting with the continuous calculus
also commutes with the measurable projections of its representation. -/
theorem continuousSpectrum_commutes (J : Op H) (hJ : IsSelfAdjoint J)
    (hJinv : J * J = 1) (hφ : ∀ f, Commute (φ f) J)
    {U : Set X} (hU : MeasurableSet U) : Commute ((continuousSpectrum φ).P U) J := by
  have hiso (v w : H.E) : ⟪J v, J w⟫_ℂ = ⟪v, w⟫_ℂ := by
    rw [← J.adjoint_inner_right, show J.adjoint = J from hJ.star_eq]
    change ⟪v, (J * J) w⟫_ℂ = _
    rw [hJinv, one_apply_eq_self]
  have heq (v : H.E) : (continuousSpectrum φ).law (J v) = (continuousSpectrum φ).law v := by
    simp only [continuousSpectrum_law, continuousLaw]
    congr 1
    ext f
    change (⟪J v, φ (embedReal f) (J v)⟫_ℂ).re = (⟪v, φ (embedReal f) v⟫_ℂ).re
    have h := congrArg (fun T : Op H => T v) (hφ (embedReal f)).eq
    change φ (embedReal f) (J v) = J (φ (embedReal f) v) at h
    rw [h, hiso]
  let P := (continuousSpectrum φ).P U
  have hjp : J * P * J = P := by
    apply operatorDiag
    intro v
    change ⟪v, J (P (J v))⟫_ℂ = ⟪v, P v⟫_ℂ
    rw [← J.adjoint_inner_left, show J.adjoint = J from hJ.star_eq]
    change ⟪J v, (continuousSpectrum φ).P U (J v)⟫_ℂ = ⟪v, (continuousSpectrum φ).P U v⟫_ℂ
    rw [← boundedInd _ hU, boundedDiag _ (indBB hU), boundedDiag _ (indBB hU), heq]
  show P * J = J * P
  calc
    P * J = J * (J * P * J) := by
      rw [← mul_assoc J (J * P) J, ← mul_assoc J J P, hJinv, one_mul]
    _ = J * P := by rw [hjp]


/-- Real continuous scalar tests determine whether conjugate reflection
preserves every measurable event. -/
private theorem continuousSpectrum_mate (J : H.E →SL[starRingEnd ℂ] H.E)
    (inv : Function.Involutive J) (anti : ∀ u v, ⟪J u, J v⟫_ℂ = star ⟪u, v⟫_ℂ)
    (hφ : ∀ f : C_c(X, ℝ), Function.Commute (φ (embedReal f)) J)
    {U : Set X} (hU : MeasurableSet U) :
    Function.Commute ((continuousSpectrum φ).P U) J := by
  let P := (continuousSpectrum φ).P U
  have hlaw (v : H.E) : (continuousSpectrum φ).law (J v) =
      (continuousSpectrum φ).law v := by
    simp only [continuousSpectrum_law, continuousLaw]
    congr 1
    ext f
    change (⟪J v, φ (embedReal f) (J v)⟫_ℂ).re = (⟪v, φ (embedReal f) v⟫_ℂ).re
    rw [hφ f v, anti]
    rfl
  let Q : Op H :=
    { toFun := fun v => J (P (J v))
      map_add' := by intro v w; simp only [map_add]
      map_smul' := by intro a v; simp only [map_smulₛₗ, starRingEnd_apply, RingHom.id_apply, star_star]
      cont := J.continuous.comp (P.continuous.comp J.continuous) }
  have heq : Q = P := by
    apply operatorDiag
    intro v
    have hj : ⟪v, Q v⟫_ℂ = star ⟪J v, P (J v)⟫_ℂ := by
      change ⟪v, J (P (J v))⟫_ℂ = _
      simpa only [inv v] using anti (J v) (P (J v))
    have hr := ((continuousSpectrum φ).symm U hU).isSymmetric.coe_re_inner_self_apply (J v)
    change ((⟪J v, P (J v)⟫_ℂ).re : ℂ) = ⟪J v, P (J v)⟫_ℂ at hr
    rw [hj, show star ⟪J v, P (J v)⟫_ℂ = ⟪J v, P (J v)⟫_ℂ by
      conv_lhs => rw [← hr, Complex.star_def, Complex.conj_ofReal]
      exact hr]
    change ⟪J v, (continuousSpectrum φ).P U (J v)⟫_ℂ =
      ⟪v, (continuousSpectrum φ).P U v⟫_ℂ
    rw [← boundedInd _ hU, boundedDiag _ (indBB hU), boundedDiag _ (indBB hU), hlaw]
  intro v
  have h := congrArg (fun A : Op H => A (J v)) heq
  change J (P (J (J v))) = P (J v) at h
  simpa only [inv v] using h.symm

end ContinuousLaws

section Block

variable {H : Hilbert} (T : Op H) (hT : IsSelfAdjoint T)

private def realLabel : C(spectrum ℂ T, spectrum ℝ T) :=
  ⟨Subtype.map (fun z : ℂ => z.re) hT.spectrumRestricts.subset_preimage,
    Complex.continuous_re.subtype_map (fun _ hz => hT.spectrumRestricts.subset_preimage hz)⟩

/-- The complex continuous calculus on the compact real spectrum. -/
def continuousCalculus : C(spectrum ℝ T, ℂ) →⋆ₐ[ℂ] Op H :=
  (cfcHom hT.isStarNormal).comp (ContinuousMap.compStarAlgHom' ℂ ℂ (realLabel T hT))

private def coordinate : C(spectrum ℝ T, ℂ) :=
  ⟨fun e => (e.val : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

private theorem continuousCalculus_coordinate : continuousCalculus T hT (coordinate T) = T := by
  unfold continuousCalculus
  rw [StarAlgHom.comp_apply]
  convert cfcHom_id hT.isStarNormal using 2
  ext z
  exact hT.spectrumRestricts.rightInvOn z.property

/-- The real-valued spectrum, obtained by inclusion of the compact real spectrum into the
real line. -/
def boundedSpectrum : Spectrum H :=
  (marginal (continuousSpectrum (continuousCalculus T hT))
    (measurable_subtype_coe : Measurable (Subtype.val : spectrum ℝ T → ℝ))).spectral


private def realEmbed : C(spectrum ℝ T, ℝ) →⋆ₐ[ℝ] C(spectrum ℝ T, ℂ) :=
  ContinuousMap.compStarAlgHom _ (.ofId ℝ ℂ) Complex.continuous_ofReal

private theorem realCalculus_mate (J : H.E →SL[starRingEnd ℂ] H.E)
    (hJ : Function.Commute T J) (f : C(spectrum ℝ T, ℝ)) :
    Function.Commute (continuousCalculus T hT (realEmbed T f)) J := by
  let ψ := ((continuousCalculus T hT).restrictScalars ℝ).comp (realEmbed T)
  change Function.Commute (ψ f) J
  have hψ : Continuous ψ :=
    (cfcHom_continuous hT.isStarNormal).comp
      ((ContinuousMap.continuous_precomp _).comp
        (ContinuousMap.continuous_postcomp _))
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    change Function.Commute (ψ (algebraMap ℝ _ r)) J
    rw [AlgHomClass.commutes]
    intro v
    change (r : ℂ) • J v = J ((r : ℂ) • v)
    have hconj : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    rw [J.map_smulₛₗ, hconj]
  | id =>
    change Function.Commute (continuousCalculus T hT (coordinate T)) J
    rwa [continuousCalculus_coordinate]
  | star_id =>
    rw [star_trivial]
    change Function.Commute (continuousCalculus T hT (coordinate T)) J
    rwa [continuousCalculus_coordinate]
  | add f g hf hg =>
    rw [map_add]
    intro v
    change ψ f (J v) + ψ g (J v) = J (ψ f v + ψ g v)
    rw [map_add, hf v, hg v]
  | mul f g hf hg =>
    rw [map_mul]
    exact hf.comp_left hg
  | frequently f hf =>
    let S := {A : Op H | Function.Commute A J}
    have hS : IsClosed S := by
      change IsClosed {A : Op H | ∀ v : H.E, A (J v) = J (A v)}
      rw [show {A : Op H | ∀ v : H.E, A (J v) = J (A v)} =
        ⋂ v : H.E, {A : Op H | A (J v) = J (A v)} by ext; simp]
      exact isClosed_iInter fun v =>
        isClosed_eq (ContinuousLinearMap.apply ℂ _ (J v)).continuous
          (J.continuous.comp (ContinuousLinearMap.apply ℂ _ v).continuous)
    change ψ f ∈ S
    rw [← hS.closure_eq]
    exact mem_closure_of_frequently_of_tendsto hf (hψ.tendsto f)

/-- A conjugate-linear involutive isometry commuting with a bounded
self-adjoint block commutes with its real spectral projections. -/
theorem boundedSpectrum_mate (J : H.E →SL[starRingEnd ℂ] H.E)
    (inv : Function.Involutive J) (anti : ∀ u v, ⟪J u, J v⟫_ℂ = star ⟪u, v⟫_ℂ)
    (hJ : Function.Commute T J) {U : Set ℝ} (hU : MeasurableSet U) :
    Function.Commute ((boundedSpectrum T hT).P U) J := by
  change Function.Commute
    ((continuousSpectrum (continuousCalculus T hT)).P (Subtype.val ⁻¹' U)) J
  refine continuousSpectrum_mate (continuousCalculus T hT) J inv anti ?_
    (measurable_subtype_coe hU)
  intro f
  exact realCalculus_mate T hT J hJ f.toContinuousMap

/-- The canonical spectral graph is the everywhere-defined graph of the
original bounded self-adjoint block. -/
theorem boundedSpectrum_operator : (boundedSpectrum T hT).operator = everywhere T := by
  apply graphExt
  intro v w
  change Graph ((boundedSpectrum T hT).mult freq) v w ↔ Graph (everywhere T) v w
  rw [boundedSpectrum, marginalGraph _ measurable_subtype_coe freqMeas]
  change Graph ((continuousSpectrum (continuousCalculus T hT)).mult (coordinate T)) v w ↔ _
  rw [(continuousSpectrum (continuousCalculus T hT)).agrees _ (continuous_bb (coordinate T)),
    continuousSpectrum_bounded, continuousCalculus_coordinate]

/-- Every scalar law of the real resolution is supported on the actual
operator spectrum. -/
theorem boundedSpectrum_law_support (v : H.E) : (boundedSpectrum T hT).law v (spectrum ℝ T)ᶜ = 0 := by
  change ((continuousSpectrum (continuousCalculus T hT)).law v).map Subtype.val (spectrum ℝ T)ᶜ = 0
  rw [Measure.map_apply measurable_subtype_coe (spectrum.isClosed T).measurableSet.compl]
  have he : (Subtype.val : spectrum ℝ T → ℝ) ⁻¹' (spectrum ℝ T)ᶜ = ∅ := by
    ext z
    exact ⟨fun h => h z.property, False.elim⟩
  rw [he, measure_empty]

/-- The projector for the complement of the operator spectrum vanishes. -/
theorem boundedSpectrum_support : (boundedSpectrum T hT).P (spectrum ℝ T)ᶜ = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [zero_apply]
  exact (lawZero _ (spectrum.isClosed T).measurableSet.compl v).mp (boundedSpectrum_law_support T hT v)

/-- Every cut containing the full real spectrum is the identity. -/
theorem boundedSpectrum_cut_of_subset {U : Set ℝ} (hU : spectrum ℝ T ⊆ U) :
    (boundedSpectrum T hT).P U = 1 := by
  change (continuousSpectrum (continuousCalculus T hT)).P ((Subtype.val : spectrum ℝ T → ℝ) ⁻¹' U) = 1
  have hpre : (Subtype.val : spectrum ℝ T → ℝ) ⁻¹' U = Set.univ :=
    Set.eq_univ_of_forall (fun z => hU z.property)
  rw [hpre]
  exact (continuousSpectrum (continuousCalculus T hT)).unit

/-- Operator order bounds give the corresponding closed spectral window. -/
theorem boundedSpectrum_cut_Icc {l u : ℝ}
    (hl : algebraMap ℝ (Op H) l ≤ T) (hu : T ≤ algebraMap ℝ (Op H) u) :
    (boundedSpectrum T hT).P (Set.Icc l u) = 1 := by
  apply boundedSpectrum_cut_of_subset
  intro e he
  exact ⟨(algebraMap_le_iff_le_spectrum hT).mp hl e he,
    (le_algebraMap_iff_spectrum_le hT).mp hu e he⟩

/-- Every measurable spectral cut of a bounded self-adjoint block
commutes with a commuting orthogonal projection. -/
theorem boundedSpectrum_commutes (Q : Op H) (hQ : IsStarProjection Q)
    (hTQ : Commute T Q) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute ((boundedSpectrum T hT).P U) Q := by
  let J := Q + Q - 1
  have hJ : IsSelfAdjoint J := (hQ.isSelfAdjoint.add hQ.isSelfAdjoint).sub (show star (1 : Op H) = 1 from star_one _)
  have hJinv : J * J = 1 := by
    dsimp only [J]
    simp only [sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add]
    rw [show Q * Q = Q from hQ.isIdempotentElem]
    abel
  have hTJ : Commute T J :=
    (hTQ.add_right hTQ).sub_right (Commute.one_right T)
  have hCalc (f : C(spectrum ℝ T, ℂ)) : Commute (continuousCalculus T hT f) J := by
    unfold continuousCalculus
    rw [StarAlgHom.comp_apply]
    exact Commute.cfcHom hT.isStarNormal hTJ
      (by rwa [hT.star_eq]) _
  have h := continuousSpectrum_commutes (continuousCalculus T hT) J hJ hJinv hCalc
    (hU.preimage measurable_subtype_coe)
  let P := (boundedSpectrum T hT).P U
  have hPJ : Commute P J := h
  have hh := hPJ.eq
  change P * (Q + Q - 1) = (Q + Q - 1) * P at hh
  rw [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, sub_left_inj] at hh
  show P * Q = Q * P
  ext v
  have hv := congrArg (fun S : Op H => S v) hh
  change (P * Q) v + (P * Q) v = (Q * P) v + (Q * P) v at hv
  rw [← two_smul ℝ, ← two_smul ℝ] at hv
  exact smul_right_injective H.E (by norm_num : (2 : ℝ) ≠ 0) hv

end Block

end QG.Scalar.Binding.BoundedBlockSpectrum
