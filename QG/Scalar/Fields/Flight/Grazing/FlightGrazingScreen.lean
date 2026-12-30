import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

/-! The physical Cartesian screen projection on momentum Lebesgue L². -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 900000

private def grazingFibreProject (k : Space3) (x : RealFrameFibre) : RealFrameFibre :=
  WithLp.toLp 2 (radialMeshFibreProjection k (WithLp.ofLp x))

private theorem grazingFibreProject_add (k : Space3) (x y : RealFrameFibre) :
    grazingFibreProject k (x + y) = grazingFibreProject k x + grazingFibreProject k y := by
  ext a
  simp only [grazingFibreProject, radialMeshFibreProjection, PiLp.add_apply,
    WithLp.ofLp_toLp, add_mul, Finset.sum_add_distrib]

private theorem grazingFibreProject_smul (k : Space3) (z : ℂ) (x : RealFrameFibre) :
    grazingFibreProject k (z • x) = z • grazingFibreProject k x := by
  ext a
  simp only [grazingFibreProject, radialMeshFibreProjection, PiLp.smul_apply,
    WithLp.ofLp_toLp, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem grazingFibreProject_norm_le (k : Space3) (x : RealFrameFibre) :
    ‖grazingFibreProject k x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  exact radialMeshFibreProjection_sum_norm_sq_le k (WithLp.ofLp x)

private theorem grazingProject_memLp (v : RealFrameAmbient) :
    MemLp (fun k => grazingFibreProject k (v k)) 2 volume := by
  apply (Lp.memLp v).of_le _ (Eventually.of_forall fun k => grazingFibreProject_norm_le k (v k))
  have hcoord (a : Component) : AEMeasurable (fun k : Space3 => v k a) volume :=
    (PiLp.continuous_apply 2 (fun _ : Component => ℂ) a).measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable v).aemeasurable
  have hproject :
      AEMeasurable (fun k : Space3 => radialMeshFibreProjection k (WithLp.ofLp (v k))) volume := by
    apply AEMeasurable.of_eval
    intro b
    have he : (fun k : Space3 => radialMeshFibreProjection k (WithLp.ofLp (v k)) b) =
        ∑ a : Component, (fun k : Space3 => v k a) * (fun k => screenCoordinate a k b) := by
      funext k
      simp only [radialMeshFibreProjection, Finset.sum_apply, Pi.mul_apply]
    rw [he]
    exact Finset.aemeasurable_sum _ fun a _ =>
      (hcoord a).mul (measurable_screenCoordinate a b).aemeasurable
  exact ((PiLp.continuous_toLp 2 (fun _ : Component => ℂ)).measurable.comp_aemeasurable
    hproject).aestronglyMeasurable

private def grazingProjectValue (v : RealFrameAmbient) : RealFrameAmbient :=
  (grazingProject_memLp v).toLp _

private theorem grazingProjectValue_ae (v : RealFrameAmbient) :
    grazingProjectValue v =ᵐ[volume] fun k => grazingFibreProject k (v k) :=
  (grazingProject_memLp v).coeFn_toLp

private def grazingScreenValue (v : RealFrameAmbient) : amplitudeSpace :=
  ⟨grazingProjectValue v, by
    change ∀ᵐ k ∂volume, Screen k (WithLp.ofLp (grazingProjectValue v k))
    filter_upwards [grazingProjectValue_ae v] with k hk
    rw [hk]
    exact radialMeshFibreProjection_screen k (WithLp.ofLp (v k))⟩

/-- The pointwise scalar-plus-TT projection is a retraction onto the screen
and decreases the squared norm on every measurable momentum set. -/
theorem flight_grazing_screen :
    ∃ P : RealFrameAmbient →L[ℂ] amplitudeSpace, ‖P‖ ≤ 1 ∧
      (∀ u : amplitudeSpace, P u.val = u) ∧
      ∀ v : RealFrameAmbient,
        (∀ᵐ k ∂volume, frameRep (P v).val k = radialMeshFibreProjection k (frameRep v k)) ∧
        ∀ (S : Set Space3), MeasurableSet S →
          (∫ k in S, ∑ a, ‖frameRep (P v).val k a‖^2) ≤
            ∫ k in S, ∑ a, ‖frameRep v k a‖^2 := by
  let P₀ : RealFrameAmbient →ₗ[ℂ] amplitudeSpace := {
    toFun := grazingScreenValue
    map_add' := fun x y => by
      apply Subtype.ext
      change grazingProjectValue (x + y) = grazingProjectValue x + grazingProjectValue y
      apply Lp.ext
      filter_upwards [grazingProjectValue_ae (x + y), grazingProjectValue_ae x,
        grazingProjectValue_ae y, Lp.coeFn_add x y,
        Lp.coeFn_add (grazingProjectValue x) (grazingProjectValue y)] with k hxy hx hy h₁ h₂
      rw [hxy, h₁, h₂, Pi.add_apply, Pi.add_apply, hx, hy, grazingFibreProject_add]
    map_smul' := fun z x => by
      apply Subtype.ext
      change grazingProjectValue (z • x) = z • grazingProjectValue x
      apply Lp.ext
      filter_upwards [grazingProjectValue_ae (z • x), grazingProjectValue_ae x,
        Lp.coeFn_smul z x, Lp.coeFn_smul z (grazingProjectValue x)] with k hzx hx h₁ h₂
      rw [hzx, h₁, h₂, Pi.smul_apply, Pi.smul_apply, hx, grazingFibreProject_smul] }
  have hbound (v : RealFrameAmbient) : ‖P₀ v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    change ‖grazingProjectValue v‖ ≤ ‖v‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [grazingProjectValue_ae v] with k hk
    rw [hk]
    exact grazingFibreProject_norm_le k (v k)
  let P := P₀.mkContinuous 1 hbound
  have hP (v : RealFrameAmbient) : (P v).val = grazingProjectValue v := rfl
  have hrepr (v : RealFrameAmbient) :
      ∀ᵐ k ∂volume, frameRep (P v).val k = radialMeshFibreProjection k (frameRep v k) := by
    filter_upwards [grazingProjectValue_ae v] with k hk
    change WithLp.ofLp (grazingProjectValue v k) = radialMeshFibreProjection k (WithLp.ofLp (v k))
    exact congrArg WithLp.ofLp hk
  refine ⟨P, P₀.mkContinuous_norm_le zero_le_one hbound, ?_, ?_⟩
  · intro u
    apply Subtype.ext
    rw [hP]
    apply Lp.ext
    have hs : ∀ᵐ k ∂volume, Screen k (frameRep u.val k) := u.property
    filter_upwards [grazingProjectValue_ae u.val, hs,
      Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hProj hScreen hk
    rw [hProj]
    unfold grazingFibreProject
    change Screen k (WithLp.ofLp (u.val k)) at hScreen
    rw [radialMeshFibreProjection_eq_of_screen hk hScreen, WithLp.toLp_ofLp]
  · intro v
    refine ⟨hrepr v, fun S _ => ?_⟩
    have henergy (x : RealFrameAmbient) : Integrable (fun k => ∑ a, ‖frameRep x k a‖ ^ 2) volume := by
      simpa only [frameRep, EuclideanSpace.norm_sq_eq] using
        (Lp.memLp x).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    apply setIntegral_mono_ae (henergy (P v).val).integrableOn (henergy v).integrableOn
    filter_upwards [hrepr v] with k hk
    rw [hk]
    exact radialMeshFibreProjection_sum_norm_sq_le k (frameRep v k)

end QG.Scalar.Fields
