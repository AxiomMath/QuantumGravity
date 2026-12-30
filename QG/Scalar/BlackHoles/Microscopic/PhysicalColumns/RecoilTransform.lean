import QG.Canonical.BlackHoles.ClockChart
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The signed recoil transform on the original Hilbert-valued carrier,
with the angular-frequency normalization of the canonical kernel. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Microscopic.RecoilTransform

open QG.Canonical.BH.IdleLaw QG.ScalarModel.BH.IdleLaw

private abbrev EuclideanFour := WithLp 2 Four

private abbrev EuclideanSpaceL2 (H : Hilbert) :=
  Lp H.E 2 (volume : Measure EuclideanFour)

private def coordinates : EuclideanFour ≃ᵐ Four :=
  (MeasurableEquiv.toLp 2 Four).symm

private theorem coordinates_preserving : MeasurePreserving coordinates volume volume :=
  WithLp.volume_preserving_ofLp ℝ Space3

private theorem coordinates_symm_preserving :
    MeasurePreserving coordinates.symm volume volume :=
  coordinates_preserving.symm coordinates

private theorem euclidean_dimension : Module.finrank ℝ EuclideanFour = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ Four).finrank_eq, Module.finrank_prod]
  norm_num [Space3, finrank_euclideanSpace]

variable {H : Hilbert}

private def toEuclidean : RecoilSpace H ≃ₗᵢ[ℂ] EuclideanSpaceL2 H :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ coordinates coordinates_preserving) fun v => by
      refine ⟨Lp.compMeasurePreserving coordinates.symm coordinates_symm_preserving v, ?_⟩
      apply Lp.ext
      have h := coordinates_preserving.quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving v coordinates_symm_preserving)
      filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving coordinates.symm coordinates_symm_preserving v)
        coordinates_preserving, h] with p hp hp'
      exact hp.trans (hp'.trans (congrArg v (coordinates.symm_apply_apply p)))

private theorem toEuclidean_ae (u : RecoilSpace H) :
    toEuclidean u =ᵐ[volume] u ∘ coordinates :=
  Lp.coeFn_compMeasurePreserving u coordinates_preserving

private theorem fromEuclidean_ae (v : EuclideanSpaceL2 H) :
    toEuclidean.symm v =ᵐ[volume] v ∘ coordinates.symm := by
  have h := coordinates_symm_preserving.quasiMeasurePreserving.ae
    (toEuclidean_ae (toEuclidean.symm v))
  filter_upwards [h] with p hp
  change toEuclidean (toEuclidean.symm v) (coordinates.symm p) =
    toEuclidean.symm v (coordinates (coordinates.symm p)) at hp
  rw [LinearIsometryEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply] at hp
  exact hp.symm

/-- The (L^2) Fourier extension agrees with its Bochner integral
on integrable (L^2) vectors, with an arbitrary Hilbert codomain. -/
private theorem fourier_ae (u : EuclideanSpaceL2 H) (hu : Integrable (⇑u)) :
    ((𝓕 u : EuclideanSpaceL2 H) : EuclideanFour → H.E) =ᵐ[volume]
      𝓕 (⇑u : EuclideanFour → H.E) := by
  have hcont : Continuous (𝓕 (⇑u : EuclideanFour → H.E)) := by
    have he : (Real.Lp.fourierTransform (memLp_one_iff_integrable.mpr hu).toLp :
        EuclideanFour → H.E) = 𝓕 (⇑u : EuclideanFour → H.E) :=
      Real.fourierTransform_toLp _
    rw [← he]
    exact BoundedContinuousFunction.continuous _
  symm
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num))
  intro g hg hgc
  let G := (hgc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  change (∫ x, G x • 𝓕 (⇑u : EuclideanFour → H.E) x) = ∫ x, G x • (𝓕 u) x
  have hflip : (innerₗ EuclideanFour).flip = innerₗ EuclideanFour := by
    ext x y
    exact real_inner_comm x y
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ EuclideanFour) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner G.integrable hu
  rw [hflip] at hswap
  have hdist := congrArg (fun T : TemperedDistribution EuclideanFour H.E => T G)
    (Lp.fourier_toTemperedDistribution_eq u)
  have ht : (∫ x, 𝓕 (⇑G : EuclideanFour → ℂ) x • u x) = ∫ x, G x • (𝓕 u) x := by
    simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      SchwartzMap.fourier_coe] using hdist
  exact hswap.symm.trans ht

private theorem square_integral (v : EuclideanSpaceL2 H) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  exact integral_congr_ae (ae_of_all _ fun p => (norm_sq_eq_re_inner (𝕜 := ℂ) (v p)).symm)

private def dilationValue (a : ℝ) (u : EuclideanSpaceL2 H) (p : EuclideanFour) : H.E :=
  ((a ^ 2 : ℝ) : ℂ) • u (a • p)

private theorem dilation_memLp {a : ℝ} (ha : 0 < a) (u : EuclideanSpaceL2 H) :
    MemLp (dilationValue a u) 2 volume := by
  have h := Lp.memLp u
  have hmeas := (h.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume ha.ne')).const_smul ((a ^ 2 : ℝ) : ℂ)
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  change Integrable (fun p => ‖dilationValue a u p‖ ^ 2)
  have hnorm := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  simpa only [dilationValue, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg a),
    mul_pow] using (hnorm.comp_smul ha.ne').const_mul ((a ^ 2) ^ 2)

private def dilated {a : ℝ} (ha : 0 < a) (u : EuclideanSpaceL2 H) : EuclideanSpaceL2 H :=
  (dilation_memLp ha u).toLp _

private theorem dilated_ae {a : ℝ} (ha : 0 < a) (u : EuclideanSpaceL2 H) :
    dilated ha u =ᵐ[volume] dilationValue a u :=
  (dilation_memLp ha u).coeFn_toLp

private def dilationMap {a : ℝ} (ha : 0 < a) :
    EuclideanSpaceL2 H →ₗᵢ[ℂ] EuclideanSpaceL2 H where
  toFun := dilated ha
  map_add' u v := by
    apply Lp.ext
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure EuclideanFour) ha.ne').ae
      (Lp.coeFn_add u v)
    filter_upwards [dilated_ae ha (u + v), dilated_ae ha u, dilated_ae ha v,
      Lp.coeFn_add (dilated ha u) (dilated ha v), h] with p huv hu hv hsum h'
    change dilated ha (u + v) p = (dilated ha u + dilated ha v) p
    rw [huv, hsum, Pi.add_apply, hu, hv]
    simp only [dilationValue, h', Pi.add_apply, smul_add]
  map_smul' z u := by
    apply Lp.ext
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure EuclideanFour) ha.ne').ae
      (Lp.coeFn_smul z u)
    filter_upwards [dilated_ae ha (z • u), dilated_ae ha u,
      Lp.coeFn_smul z (dilated ha u), h] with p hzu hu hmul h'
    change dilated ha (z • u) p = (z • dilated ha u) p
    rw [hzu, hmul, Pi.smul_apply, hu]
    simp only [dilationValue, h', Pi.smul_apply, smul_comm z]
  norm_map' u := by
    change ‖dilated ha u‖ = ‖u‖
    have h : ‖dilated ha u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [square_integral, square_integral]
      calc
        _ = ∫ p, ‖dilationValue a u p‖ ^ 2 :=
          integral_congr_ae ((dilated_ae ha u).mono fun _ hp => congrArg (fun z : H.E => ‖z‖ ^ 2) hp)
        _ = _ := by
          simp only [dilationValue, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg a), mul_pow, integral_const_mul]
          rw [Measure.integral_comp_smul_of_nonneg volume (fun p => ‖u p‖ ^ 2) a (hR := ha.le),
            euclidean_dimension, smul_eq_mul, ← mul_assoc, ← pow_mul]
          norm_num
          rw [mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
    nlinarith only [h, norm_nonneg (dilated ha u), norm_nonneg u]

private def dilation {a : ℝ} (ha : 0 < a) :
    EuclideanSpaceL2 H ≃ₗᵢ[ℂ] EuclideanSpaceL2 H :=
  LinearIsometryEquiv.ofSurjective (dilationMap ha) fun u => by
    let hInv := inv_pos.mpr ha
    refine ⟨dilated hInv u, Lp.ext ?_⟩
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure EuclideanFour) ha.ne').ae
      (dilated_ae hInv u)
    filter_upwards [dilated_ae ha (dilated hInv u), h] with p hp hp'
    change dilated ha (dilated hInv u) p = u p
    rw [hp]
    unfold dilationValue at hp' ⊢
    rw [hp', smul_smul a⁻¹ a, inv_mul_cancel₀ ha.ne', one_smul, smul_smul,
      ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ ha.ne']
    simp

private def angularScale : ℝ := (2 * Real.pi)⁻¹

private theorem angularScale_pos : 0 < angularScale := by unfold angularScale; positivity

private theorem kernel_change (u : Four → H.E) (p : Four) :
    ((angularScale ^ 2 : ℝ) : ℂ) • (𝓕 (u ∘ coordinates)) (angularScale • coordinates.symm p) =
      recoilFourier (H := H) u p.1 p.2 := by
  rw [recoilFourier, ← coordinates_preserving.integral_comp', Real.fourier_eq',
    ← integral_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  have hPhase : (2 * Real.pi) * ⟪q, angularScale • coordinates.symm p⟫_ℝ =
      p.1 * (coordinates q).1 + ⟪p.2, (coordinates q).2⟫_ℝ := by
    rw [real_inner_smul_right, ← mul_assoc]
    have hc : (2 * Real.pi) * angularScale = 1 := by
      exact mul_inv_cancel₀ (by positivity)
    rw [hc, one_mul, real_inner_comm, WithLp.prod_inner_apply]
    simp only [coordinates, MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.coe_toLp_symm, WithLp.ofLp_toLp, Real.inner_apply]
  have hNeg : -2 * Real.pi * ⟪q, angularScale • coordinates.symm p⟫_ℝ =
      -(p.1 * (coordinates q).1 + ⟪p.2, (coordinates q).2⟫_ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) from rfl, neg_mul, neg_mul, hPhase]
  simp only [Function.comp_apply, hNeg, smul_smul]
  congr 1
  simp only [recoilPhase, cis, angularScale, inv_pow, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, div_eq_mul_inv]
  rw [mul_comm Complex.I, mul_comm]

/-- The canonical recoil transform is the full Hilbert-valued Fourier
unitary in the measure-preserving Euclidean product coordinates,
followed by the normalized angular-frequency dilation. -/
def canonical (H : Hilbert) : QG.Canonical.BH.IdleLaw.RecoilTransform H where
  fourier := toEuclidean.trans
    ((Lp.fourierTransformₗᵢ EuclideanFour H.E).trans ((dilation angularScale_pos).trans toEuclidean.symm))
  kernel u hu := by
    let uE := toEuclidean u
    have hE : Integrable (⇑uE) := by
      apply Integrable.congr _ (toEuclidean_ae u).symm
      exact (coordinates_preserving.integrable_comp_emb coordinates.measurableEmbedding).mpr hu
    let F : EuclideanSpaceL2 H := 𝓕 uE
    have hFourier : (⇑F : EuclideanFour → H.E) =ᵐ[volume] 𝓕 (u ∘ coordinates) :=
      (fourier_ae uE hE).trans (ae_of_all _ (Real.fourier_congr_ae (toEuclidean_ae u)))
    have hScaled := (Measure.quasiMeasurePreserving_smul (volume : Measure EuclideanFour)
      angularScale_pos.ne').ae hFourier
    have hDilation := coordinates_symm_preserving.quasiMeasurePreserving.ae (dilated_ae angularScale_pos F)
    have hIntegral := coordinates_symm_preserving.quasiMeasurePreserving.ae hScaled
    change (⇑(toEuclidean.symm (dilated angularScale_pos F)) : Four → H.E) =ᵐ[volume] _
    filter_upwards [fromEuclidean_ae (dilated angularScale_pos F), hDilation, hIntegral]
      with p hp hp' hFp
    rw [hp, Function.comp_apply, hp']
    unfold dilationValue
    rw [hFp]
    exact kernel_change u p

/-- Precut uses the identical coefficient space and kernel. -/
theorem precut_kernel (H : Hilbert) (u : QG.Canonical.Precut.Space H) (hu : Integrable (⇑u)) :
    ∀ᵐ p ∂(volume : Measure Four), (canonical H).fourier u p =
      recoilFourier (H := H) u p.1 p.2 :=
  (canonical H).kernel u hu

/-- The kernel formula for any integrable square-integrable
representative in the original Lebesgue product coordinates. -/
theorem kernel_of_memLp (H : Hilbert) {u : Four → H.E} (h₂ : MemLp u 2 volume)
    (h₁ : Integrable u) :
    ∀ᵐ p ∂(volume : Measure Four), (canonical H).fourier (h₂.toLp u) p =
      recoilFourier (H := H) u p.1 p.2 := by
  have hLp : Integrable (⇑(h₂.toLp u)) := h₁.congr h₂.coeFn_toLp.symm
  filter_upwards [(canonical H).kernel (h₂.toLp u) hLp] with p hp
  rw [hp]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with q hq
  rw [hq]

end QG.Scalar.Microscopic.RecoilTransform
