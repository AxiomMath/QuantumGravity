import QG.ScalarModel.LabFrame
import QG.Geometry.Constraints.SignMultiplier
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The normalized Hilbert-valued forty-position inverse Fourier step. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab

private abbrev FrameEuclidean := EuclideanSpace ℝ (Fin 40 × Axis)

private def frameCurry := MeasurableEquiv.curry (Fin 40) Axis ℝ

private theorem frameCurry_preserving : MeasurePreserving frameCurry := by
  have h : MeasurePreserving frameCurry.symm := by
    refine ⟨frameCurry.symm.measurable, ?_⟩
    symm
    apply Measure.pi_eq
    intro S hS
    have hpre : frameCurry.symm ⁻¹' (Set.pi Set.univ S) =
        Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => S (i,j))) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h i j => h (i,j), fun h p => h p.1 p.2⟩
    rw [Measure.map_apply frameCurry.symm.measurable (MeasurableSet.univ_pi hS), hpre,
      volume_pi_pi, Fintype.prod_prod_type]
    simp only [volume_pi_pi]
  exact h.symm frameCurry.symm

private def frameCoordinates : FrameEuclidean ≃ᵐ Forty :=
  ((MeasurableEquiv.toLp 2 ((Fin 40 × Axis) → ℝ)).symm.trans frameCurry).trans
    (MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.toLp 2 (Axis → ℝ)))

private theorem frameCoordinates_preserving : MeasurePreserving frameCoordinates :=
  (volume_preserving_pi fun _ : Fin 40 => PiLp.volume_preserving_toLp Axis).comp
    (frameCurry_preserving.comp (PiLp.volume_preserving_ofLp (Fin 40 × Axis)))

private theorem frameCoordinates_inner (p X : FrameEuclidean) :
    (∑ i, ⟪frameCoordinates p i, frameCoordinates X i⟫_ℝ) = ⟪p, X⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem integral_inverse_test {f : FrameEuclidean → V} (hf : Integrable f)
    (φ : 𝓢(FrameEuclidean, ℂ)) :
    (∫ x, φ x • 𝓕⁻ f x) = ∫ ξ, (𝓕⁻ φ) ξ • f ξ := by
  have hcont : Continuous (fun z : FrameEuclidean × FrameEuclidean => ((-innerₗ FrameEuclidean) z.1) z.2) := by
    change Continuous (fun z : FrameEuclidean × FrameEuclidean => -⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hflip : (-innerₗ FrameEuclidean).flip = -innerₗ FrameEuclidean := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hcont φ.integrable hf
  rw [hflip] at hs
  change (∫ ξ, 𝓕⁻ (⇑φ) ξ • f ξ) = ∫ x, φ x • 𝓕⁻ f x at hs
  simpa only [SchwartzMap.fourierInv_coe] using hs.symm

/-- The inverse transform of a Hilbert-valued L¹ and L² function is
represented by the ordinary Bochner Fourier integral. -/
private theorem frame_fourierInv_ae_eq_Lp {f : FrameEuclidean → V} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    (𝓕⁻ f) =ᵐ[volume] ((𝓕⁻ (hf₂.toLp f) : Lp V 2 (volume : Measure FrameEuclidean)) : FrameEuclidean → V) := by
  let F : Lp V 2 (volume : Measure FrameEuclidean) := 𝓕⁻ (hf₂.toLp f)
  have hbounded : (Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr hf).toLp :
      FrameEuclidean → V) = 𝓕⁻ f := Real.Lp.fourierTransformInv_toLp _
  have hcont : Continuous (𝓕⁻ f) := by
    rw [← hbounded]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hφc
  let ψ : FrameEuclidean → ℂ := Complex.ofRealCLM ∘ φ
  have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
  have hψ := Complex.ofRealCLM.contDiff.comp hφ
  let Ψ := hψc.toSchwartzMap hψ
  change (∫ x, Ψ x • 𝓕⁻ f x) = ∫ x, Ψ x • F x
  rw [integral_inverse_test hf Ψ]
  calc
    (∫ ξ, (𝓕⁻ Ψ) ξ • f ξ) = ∫ ξ, (𝓕⁻ Ψ) ξ • hf₂.toLp f ξ := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with ξ hξ
      rw [hξ]
    _ = ∫ x, Ψ x • F x := by
      have he := congrArg (fun T : TemperedDistribution FrameEuclidean V => T Ψ)
        (Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f))
      simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
        F] using he

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
private theorem frame_toLp_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → V} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ X, ‖f X‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, ← lpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

omit [CompleteSpace V] in
private theorem frame_rescale_integral {q : ℝ} (hq : 0 < q)
    {f : FrameEuclidean → V} (hf : MemLp f 2 volume) :
    (MemLp (fun X => q ^ 60 • f (q • X)) 2 volume) ∧
      (∫ X, ‖q ^ 60 • f (q • X)‖ ^ 2) = ∫ X, ‖f X‖ ^ 2 := by
  have hm : AEStronglyMeasurable (fun X => q ^ 60 • f (q • X)) volume :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hq.ne')).const_smul (q ^ 60)
  have hnorm (X : FrameEuclidean) :
      ‖q ^ 60 • f (q • X)‖ ^ 2 = q ^ 120 * ‖f (q • X)‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq.le _), mul_pow, ← pow_mul]
  constructor
  · apply (memLp_norm_iff hm).mp
    apply (memLp_two_iff_integrable_sq hm.norm).2
    simp_rw [hnorm]
    exact ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable.norm).1 hf.norm
      |>.comp_smul hq.ne').const_mul (q ^ 120)
  · simp_rw [hnorm]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun X => ‖f X‖ ^ 2)
      q (hR := hq.le), smul_eq_mul]
    have hd : Module.finrank ℝ FrameEuclidean = 120 := by
      norm_num [finrank_euclideanSpace, Fintype.card_prod]
    rw [hd, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'), one_mul]

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem frame_formula (D : Labels x j) (v : x.H.E) (X : FrameEuclidean) :
    D.atFrame v (frameCoordinates X) =
      (physicalS j * c.length / (2 * Real.pi)) ^ 60 •
        𝓕⁻ (D.momentum v ∘ frameCoordinates)
          ((physicalS j * c.length / (2 * Real.pi)) • X) := by
  let q := physicalS j * c.length / (2 * Real.pi)
  change (∫ p, positionRow c (physicalS j) p (frameCoordinates X) • D.momentum v p) =
    q ^ 60 • 𝓕⁻ (D.momentum v ∘ frameCoordinates) (q • X)
  rw [← frameCoordinates_preserving.integral_comp' (f := frameCoordinates),
    Real.fourierInv_eq', ← integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  have hscale : 2 * Real.pi * q = physicalS j * c.length := by
    dsimp [q]
    field_simp [Real.pi_ne_zero]
  have hphase : cis (physicalS j * c.length * ⟪p, X⟫_ℝ) =
      Complex.exp (↑(2 * Real.pi * ⟪p, q • X⟫_ℝ) * Complex.I) := by
    rw [real_inner_smul_right, ← mul_assoc, hscale, cis, mul_comm Complex.I]
  rw [positionRow, frameCoordinates_inner, hphase, mul_smul]
  rfl

/-- The Lebesgue inverse Fourier transform in the forty labelled momenta
preserves the squared Hilbert-valued L² norm, with the physical scale in
`positionRow`. -/
theorem labels_atFrame_plancherel (D : Labels x j) (v : x.H.E) :
    MemLp (D.atFrame v) 2 volume ∧
      (∫ X, ‖D.atFrame v X‖ ^ 2) = ∫ p, ‖D.momentum v p‖ ^ 2 := by
  let q := physicalS j * c.length / (2 * Real.pi)
  have hq : 0 < q := by
    unfold q physicalS Constants.length
    positivity [c.gravity, c.quantum, Real.pi_pos]
  let f := D.momentum v ∘ frameCoordinates
  have hf₁ : Integrable f :=
    (frameCoordinates_preserving.integrable_comp_emb frameCoordinates.measurableEmbedding).2
      (D.reads v).1
  have hf₂ : MemLp f 2 volume := (D.reads v).2.1.comp_measurePreserving frameCoordinates_preserving
  let F : Lp x.H.E 2 (volume : Measure FrameEuclidean) := 𝓕⁻ (hf₂.toLp f)
  have hF : (𝓕⁻ f) =ᵐ[volume] F := frame_fourierInv_ae_eq_Lp hf₁ hf₂
  have hMem : MemLp (𝓕⁻ f) 2 volume := (memLp_congr_ae hF).2 (Lp.memLp F)
  have hEq : (∫ X, ‖𝓕⁻ f X‖ ^ 2) = ∫ X, ‖f X‖ ^ 2 := by
    calc
      _ = ∫ X, ‖F X‖ ^ 2 := integral_congr_ae (hF.mono (fun _ h => by rw [h]))
      _ = ‖F‖ ^ 2 := by rw [← frame_toLp_norm_sq (Lp.memLp F), Lp.toLp_coeFn]
      _ = ‖hf₂.toLp f‖ ^ 2 := by
        change ‖(Lp.fourierTransformₗᵢ FrameEuclidean x.H.E).symm (hf₂.toLp f)‖ ^ 2 = _
        rw [LinearIsometryEquiv.norm_map]
      _ = _ := frame_toLp_norm_sq hf₂
  obtain ⟨hscaled, hscaled_eq⟩ := frame_rescale_integral hq hMem
  have hcomp : D.atFrame v ∘ frameCoordinates = fun X => q ^ 60 • 𝓕⁻ f (q • X) :=
    funext (frame_formula D v)
  constructor
  · have h := hscaled
    rw [← hcomp] at h
    have hback := h.comp_measurePreserving (frameCoordinates_preserving.symm (e := frameCoordinates))
    convert hback using 1
    funext X
    exact (congrArg (D.atFrame v) (frameCoordinates.apply_symm_apply X)).symm
  · rw [← frameCoordinates_preserving.integral_comp' (f := frameCoordinates)
      (g := fun X => ‖D.atFrame v X‖ ^ 2),
      ← frameCoordinates_preserving.integral_comp' (f := frameCoordinates)
      (g := fun p => ‖D.momentum v p‖ ^ 2)]
    change (∫ X, ‖(D.atFrame v ∘ frameCoordinates) X‖ ^ 2) = ∫ p, ‖f p‖ ^ 2
    rw [hcomp, hscaled_eq, hEq]

end QG.Scalar.Laboratory
