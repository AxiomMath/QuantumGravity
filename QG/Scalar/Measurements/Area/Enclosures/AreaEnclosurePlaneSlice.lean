import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The Fourier slice of the actual Lebesgue plane at the offset of the tip. -/

noncomputable section
open Filter Function MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

/-- The plane carries its Euclidean Lebesgue measure as an orthogonal subspace. -/
abbrev enclosurePlane (n : Angle) : Submodule ℝ Space3 := (ℝ ∙ n.val)ᗮ

private def enclosurePlaneOrthogonalChart (n : Angle) : WithLp 2 (ℝ × enclosurePlane n) ≃ₗᵢ[ℝ] Space3 :=
  (LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.toSpanUnitSingleton n.val (mem_sphere_zero_iff_norm.mp n.property))
    (LinearIsometryEquiv.refl ℝ (enclosurePlane n))).trans (ℝ ∙ n.val).orthogonalDecomposition.symm

private def enclosurePlaneChart (n : Angle) (b : ℝ) : ℝ × enclosurePlane n ≃ᵐ Space3 :=
  ((MeasurableEquiv.addRight (-b)).prodCongr (.refl _)).trans
    ((MeasurableEquiv.toLp 2 _).trans (enclosurePlaneOrthogonalChart n).toMeasurableEquiv)

private theorem enclosurePlaneChart_apply (n : Angle) (b s : ℝ) (y : enclosurePlane n) :
    enclosurePlaneChart n b (s,y) = (s-b) • n.val + (y : Space3) := by
  simp [enclosurePlaneChart, enclosurePlaneOrthogonalChart, sub_eq_add_neg]
  rfl

private theorem enclosurePlaneChart_preserving (n : Angle) (b : ℝ) :
    MeasurePreserving (enclosurePlaneChart n b) := by
  exact (MeasurePreserving.prod (measurePreserving_add_right volume (-b)) (MeasurePreserving.id volume)).trans
    ((WithLp.volume_preserving_toLp ℝ (enclosurePlane n)).trans
      (enclosurePlaneOrthogonalChart n).measurePreserving)

private theorem enclosurePlaneChart_inner (n : Angle) (b p s : ℝ) (y : enclosurePlane n) :
    ⟪p • n.val, enclosurePlaneChart n b (s,y)⟫_ℝ = p * (s-b) := by
  have hy : ⟪n.val, (y : Space3)⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self n.val) y.property
  rw [enclosurePlaneChart_apply, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp n.property, hy]
  ring

/-- Offset `s` is measured from `-b` along the normal. The factor converts
the two Euclidean Fourier normalizations with the original plane volume. -/
def enclosurePlaneProfile (n : Angle) (b : ℝ) (f : Function3) (s : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ y : enclosurePlane n, f ((s-b) • n.val + (y : Space3))

/-- A strictly smaller source ball gives an offset profile supported strictly
inside the physical diameter of the tip ball. -/
theorem enclosurePlaneProfile_support (n : Angle) {a b : ℝ} (hab : a < b)
    {f : Function3} (hf : tsupport f ⊆ closedBall (0 : Space3) a) :
    tsupport (enclosurePlaneProfile n b f) ⊆ Ioo 0 (2*b) := by
  suffices h : support (enclosurePlaneProfile n b f) ⊆ Icc (b-a) (b+a) by
    intro s hs
    have hs' := (closure_minimal h isClosed_Icc) hs
    exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  intro s hs
  by_contra hn
  have hDist : a < |s-b| := by
    rw [← not_le, abs_le]
    exact fun h => hn ⟨by linarith [h.1], by linarith [h.2]⟩
  apply hs
  unfold enclosurePlaneProfile
  have hZero (y : enclosurePlane n) : f ((s-b) • n.val + (y : Space3)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hy
    have hm := hf hy
    have hNorm : ‖(s-b) • n.val + (y : Space3)‖ ≤ a := by simpa [mem_closedBall, dist_zero_right] using hm
    have hNormal : ⟪n.val, (s-b) • n.val + (y : Space3)⟫_ℝ = s-b := by
      simpa [enclosurePlaneChart_apply] using enclosurePlaneChart_inner n b 1 s y
    have hCS := abs_real_inner_le_norm n.val ((s-b) • n.val + (y : Space3))
    rw [hNormal, mem_sphere_zero_iff_norm.mp n.property, one_mul] at hCS
    exact hDist.not_ge (hCS.trans hNorm)
  simp [hZero]

private theorem enclosureFourier_normalization :
    ((2 * Real.pi)⁻¹ : ℝ) / Real.sqrt (2*Real.pi) = (2*Real.pi)^(-3/2 : ℝ) := by
  let a := 2 * Real.pi
  have ha : 0 < a := by dsimp only [a]; positivity
  change a⁻¹ / Real.sqrt a = a^(-3/2 : ℝ)
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one a, ← Real.rpow_neg ha.le,
    ← Real.rpow_add ha]
  norm_num

/-- The one-dimensional transform uses the original signed frequency and
tip phase. This is a componentwise identity before angular projection and
has no angular-degree or radial-frequency restriction. -/
theorem enclosurePlaneProfile_fourierSlice (n : Angle) (b p : ℝ) {f : Function3}
    (hf : Integrable f) :
    transform1 (enclosurePlaneProfile n b f) p = Complex.exp (-Complex.I * (b*p : ℝ)) *
      transform f (p • n.val) := by
  let U := enclosurePlaneChart n b
  have hU := enclosurePlaneChart_preserving n b
  let f₀ (z : ℝ × enclosurePlane n) : ℝ := f (U z)
  have hf₀ : Integrable f₀ (volume.prod volume) := hU.integrable_comp_of_integrable hf
  have hPlane : Integrable (enclosurePlaneProfile n b f) := by
    have hi := hf₀.integral_prod_left.const_mul ((2*Real.pi)⁻¹)
    change Integrable (fun s : ℝ => (2*Real.pi)⁻¹ * ∫ y : enclosurePlane n,
      f ((s-b) • n.val + (y : Space3)))
    simpa only [f₀, U, enclosurePlaneChart_apply] using hi
  let cₚ (r : ℝ) : ℂ := cis (-p*r)
  have hc : Continuous cₚ := by unfold cₚ cis; fun_prop
  have hc₀ (r : ℝ) : ‖cₚ r‖ = 1 := by simp [cₚ, cis, Complex.norm_exp]
  let G (x : Space3) : ℂ := cₚ (b+⟪n.val,x⟫_ℝ) * f x
  have hG : Integrable G := by
    refine hf.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((hc.comp (continuous_const.add (continuous_const.inner continuous_id))).measurable.aemeasurable.mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable hf.aemeasurable)).aestronglyMeasurable
    · simp [G, hc₀]
  have hG₀ : Integrable (fun z : ℝ × enclosurePlane n => G (U z)) (volume.prod volume) :=
    hU.integrable_comp_of_integrable hG
  have hG₁ : ∫ x, G x = ∫ s : ℝ, cₚ s * (↑(∫ y : enclosurePlane n, f₀ (s,y)) : ℂ) := by
    rw [← hU.integral_comp' G]
    change (∫ z : ℝ × enclosurePlane n, G (U z) ∂volume.prod volume) = _
    rw [integral_prod _ hG₀]
    congr with s
    have he (y : enclosurePlane n) : b + ⟪n.val, U (s,y)⟫_ℝ = s := by
      have h := enclosurePlaneChart_inner n b 1 s y
      simp only [one_smul, one_mul] at h
      change b + ⟪n.val, enclosurePlaneChart n b (s,y)⟫_ℝ = s
      linarith
    simp only [G, he, integral_const_mul, integral_complex_ofReal, f₀]
  have hRaw : Integrable (fun s => cₚ s * (enclosurePlaneProfile n b f s : ℂ)) := by
    exact hPlane.norm.mono' (hc.measurable.aemeasurable.mul
      (Complex.continuous_ofReal.measurable.comp_aemeasurable hPlane.aemeasurable)).aestronglyMeasurable
      (Eventually.of_forall fun s => by simp [hc₀])
  have hLine : transform1 (enclosurePlaneProfile n b f) p =
      (∫ s, cₚ s * (enclosurePlaneProfile n b f s : ℂ)) / (Real.sqrt (2*Real.pi) : ℂ) :=
    ((intervalIntegral_tendsto_integral hRaw tendsto_neg_atTop_atBot tendsto_id).div_const _).limUnder_eq
  have hNorm : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) / (Real.sqrt (2*Real.pi) : ℂ) =
      (((2*Real.pi)^(-3/2 : ℝ) : ℝ) : ℂ) := by exact_mod_cast enclosureFourier_normalization
  have hPhase (x : Space3) : cₚ (b+⟪n.val,x⟫_ℝ) =
      Complex.exp (-Complex.I * (b*p : ℝ)) * Complex.exp (-Complex.I * ⟪p • n.val,x⟫_ℝ) := by
    unfold cₚ cis
    rw [← Complex.exp_add, real_inner_smul_left]
    push_cast
    congr 1
    ring
  unfold transform
  rw [hLine]
  have hBlock : ∫ s, cₚ s * (enclosurePlaneProfile n b f s : ℂ) =
      (((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ x, G x := by
    rw [hG₁, ← integral_const_mul]
    congr with s
    simp only [enclosurePlaneProfile, Complex.ofReal_mul, f₀, U, enclosurePlaneChart_apply]
    ring
  rw [hBlock, mul_div_right_comm, hNorm]
  simp only [G, hPhase, mul_assoc, integral_const_mul]
  ring

end QG.Scalar.Laboratory
