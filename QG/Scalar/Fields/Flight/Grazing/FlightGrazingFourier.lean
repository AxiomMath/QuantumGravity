import QG.Boson.RealFrame.Space
import QG.Scalar.Fields.Peierls.WaitAngularInverse
import QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

/-! The angular Fourier transform of the full Cartesian columns. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory
open private angularScaleLp angularScaleLp_ae angularScaleLp_norm angularRep
  angularRep_qmp angularUnit angularFactor toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel
open private complexAngularForward from QG.Scalar.Fields.Peierls.WaitAngularInverse

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem grazingScale_smul (z : ℂ) (v : FourierLp) :
    angularScaleLp (z • v) = z • angularScaleLp v := by
  apply Lp.ext
  filter_upwards [angularScaleLp_ae (z • v), angularScaleLp_ae v,
    Lp.coeFn_smul z (angularScaleLp v), angularRep_qmp.ae (Lp.coeFn_smul z v)]
    with k hscale hv hz harg
  rw [hscale, hz, Pi.smul_apply, hv]
  simpa only [angularRep, Pi.smul_apply, harg] using
    smul_comm angularFactor z (v (angularUnit⁻¹ • k))

private def grazingAngularFourier : FourierLp →L[ℂ] FourierLp where
  toFun := complexAngularForward
  map_add' := map_add complexAngularForward
  map_smul' z v := by
    change angularScaleLp (𝓕 (z • v)) = z • angularScaleLp (𝓕 v)
    have hF := (Lp.fourierTransformₗᵢ Space3 ℂ).map_smul z v
    change (𝓕 (z • v) : FourierLp) = z • (𝓕 v : FourierLp) at hF
    rw [hF, grazingScale_smul]
  cont := complexAngularForward.continuous

private theorem grazingAngularFourier_norm (v : FourierLp) : ‖grazingAngularFourier v‖ = ‖v‖ :=
  (angularScaleLp_norm _).trans ((Lp.fourierTransformₗᵢ Space3 ℂ).norm_map v)

private theorem grazingAngularFourier_schwartz (f : 𝓢(Space3, ℂ)) :
    ⇑(grazingAngularFourier (f.toLp 2 volume)) =ᵐ[volume] faceFlatComplexFourier f := by
  change ⇑(angularScaleLp (𝓕 (f.toLp 2 volume))) =ᵐ[volume] faceFlatComplexFourier f
  rw [SchwartzMap.toLp_fourier_eq]
  apply (angularScaleLp_ae _).trans
  filter_upwards [angularRep_qmp.ae ((𝓕 f).coeFn_toLp 2 volume)] with k hk
  change angularFactor • ((𝓕 f).toLp 2 volume) (angularUnit⁻¹ • k) =
    angularFactor • (𝓕 f) (angularUnit⁻¹ • k)
  rw [hk]

private theorem grazingPack_memLp (v : Component → FourierLp) :
    MemLp (packFrame (fun k a => v a k)) 2 volume :=
  (EuclideanSpace.equiv Component ℂ).symm.toContinuousLinearMap.comp_memLp'
    (MemLp.of_eval fun a => Lp.memLp (v a))

private def grazingPack (v : Component → FourierLp) : RealFrameAmbient :=
  (grazingPack_memLp v).toLp _

private theorem grazingPack_ae (v : Component → FourierLp) :
    frameRep (grazingPack v) =ᵐ[volume] fun k a => v a k :=
  (grazingPack_memLp v).coeFn_toLp.mono fun _ hk => congrArg WithLp.ofLp hk

private theorem grazingPack_norm_sq (v : Component → FourierLp) :
    ‖grazingPack v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  rw [grazingPack, toLp_norm_sq]
  simp only [EuclideanSpace.norm_sq_eq]
  change (∫ k, ∑ a, ‖v a k‖ ^ 2) = _
  rw [integral_finsetSum _ fun a _ => (Lp.memLp (v a)).integrable_norm_pow (by decide)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← toLp_norm_sq (Lp.memLp (v a)), Lp.toLp_coeFn]

private def grazingPackLinear : (Component → FourierLp) →ₗ[ℂ] RealFrameAmbient where
  toFun := grazingPack
  map_add' v w := by
    have hcols : ∀ᵐ k ∂volume, ∀ a, ((v + w) a) k = v a k + w a k :=
      ae_all_iff.2 fun a => Lp.coeFn_add (v a) (w a)
    apply frameRep_ext
    filter_upwards [grazingPack_ae (v + w), grazingPack_ae v, grazingPack_ae w,
      frameRep_add (grazingPack v) (grazingPack w), hcols] with k hvw hv hw hpack hcols
    rw [hvw, hpack, Pi.add_apply, hv, hw]
    exact funext (hcols : ∀ a, _)
  map_smul' z v := by
    have hcols : ∀ᵐ k ∂volume, ∀ a, ((z • v) a) k = z • v a k :=
      ae_all_iff.2 fun a => Lp.coeFn_smul z (v a)
    apply frameRep_ext
    filter_upwards [grazingPack_ae (z • v), grazingPack_ae v,
      frameRep_smul z (grazingPack v), hcols] with k hzv hv hpack hcols
    rw [RingHom.id_apply, hzv, hpack, Pi.smul_apply, hv]
    exact funext (hcols : ∀ a, _)

/-- The Cartesian component transforms have the radian-momentum normalization and their
squared L² norms add in the ambient fibre. -/
theorem flight_grazing_fourier :
    ∃ U : (Component → Lp ℂ 2 (volume : Measure Space3)) →L[ℂ] RealFrameAmbient,
      (∀ v, ‖U v‖^2 = ∑ a, ‖v a‖^2) ∧
      ∀ (v : Component → Lp ℂ 2 (volume : Measure Space3)) (a : Component) (f : 𝓢(Space3, ℂ)),
        (⇑(v a) =ᵐ[volume] f) →
        (fun k => frameRep (U v) k a) =ᵐ[volume] faceFlatComplexFourier f := by
  let U₀ : (Component → FourierLp) →ₗ[ℂ] RealFrameAmbient :=
    grazingPackLinear.comp (LinearMap.pi fun a =>
      grazingAngularFourier.toLinearMap.comp (LinearMap.proj a))
  have hsq (v : Component → FourierLp) : ‖U₀ v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
    change ‖grazingPack (fun a => grazingAngularFourier (v a))‖ ^ 2 = _
    rw [grazingPack_norm_sq]
    exact Finset.sum_congr rfl fun a _ => by rw [grazingAngularFourier_norm]
  have hbound (v : Component → FourierLp) :
      ‖U₀ v‖ ≤ Real.sqrt (Fintype.card Component) * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ _ : Component, ‖v‖ ^ 2 := Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v a) 2
      _ = _ := by simp [nsmul_eq_mul]
  let U := U₀.mkContinuous _ hbound
  refine ⟨U, hsq, ?_⟩
  intro v a f hf
  have hv : v a = f.toLp 2 volume :=
    Lp.ext (hf.trans (f.coeFn_toLp 2 volume).symm)
  have hcolumn : (fun k => frameRep (U v) k a) =ᵐ[volume]
      ⇑(grazingAngularFourier (v a)) :=
    (grazingPack_ae (fun b => grazingAngularFourier (v b))).mono fun _ hk => congrFun hk a
  rw [hv] at hcolumn
  exact hcolumn.trans (grazingAngularFourier_schwartz f)

end QG.Scalar.Fields
