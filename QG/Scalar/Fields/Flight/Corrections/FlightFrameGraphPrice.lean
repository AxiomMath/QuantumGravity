import QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm

/-! The physical screen preserves the simultaneous weighted slot estimate. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private normAmp_componentwise from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem flight_frame_graph_price {f g : Amp} (hg : Amplitude g)
    {u v : Component → FourierLp}
    (hu : ∀ a, ⇑(u a) =ᵐ[volume] fun k => f k a)
    (hv : ∀ᵐ k ∂volume, g k = radialMeshFibreProjection k (fun a => v a k))
    {w : Space3 → ℝ} (hw : Measurable w) (hf' : Amplitude (weightedAmp f w))
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a, MemLp (fun k => w k • u a k) 2 volume →
      MemLp (fun k => w k • v a k) 2 volume ∧
      lpNorm (fun k => w k • v a k) 2 volume ≤ M * lpNorm (fun k => w k • u a k) 2 volume) :
    Amplitude (weightedAmp g w) ∧ normAmp (weightedAmp g w) ≤ M * normAmp (weightedAmp f w) := by
  let F := weightedAmp f w
  let G := weightedAmp g w
  let U (a : Component) (k : Space3) := w k • u a k
  let V (a : Component) (k : Space3) := w k • v a k
  have hU (a : Component) : U a =ᵐ[volume] fun k => F k a :=
    (hu a).mono fun k hk => congrArg (w k • ·) hk
  have hV (a : Component) :
      MemLp (V a) 2 volume ∧ lpNorm (V a) 2 volume ≤ M * lpNorm (fun k => F k a) 2 volume := by
    obtain ⟨hm, hb⟩ := h a ((hf'.1 a).ae_eq (hU a).symm)
    have he : lpNorm (U a) 2 volume = lpNorm (fun k => F k a) 2 volume :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae (hU a))
    exact ⟨hm, hb.trans_eq (congrArg (M * ·) he)⟩
  have hcontract : ∀ᵐ k ∂volume, (∑ a, ‖G k a‖ ^ 2) ≤ ∑ a, ‖V a k‖ ^ 2 := by
    filter_upwards [hv] with k hk
    simp only [G, V, weightedAmp, hk, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (radialMeshFibreProjection_sum_norm_sq_le k (fun a => v a k)) (sq_nonneg _)
  have hV_sq (a : Component) : Integrable (fun k => ‖V a k‖ ^ 2) volume :=
    ((hV a).1).integrable_norm_pow (by decide)
  have hV_sum : Integrable (fun k => ∑ a, ‖V a k‖ ^ 2) volume :=
    integrable_finsetSum _ (fun a _ => hV_sq a)
  have hG_mem (a : Component) : MemLp (fun k => G k a) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun k => G k a) volume :=
      hw.aestronglyMeasurable.smul (hg.1 a).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
    refine hV_sum.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [hcontract] with k hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (fun b _ => sq_nonneg ‖G k b‖) (Finset.mem_univ a)).trans hk
  have hG_sq (a : Component) : Integrable (fun k => ‖G k a‖ ^ 2) volume :=
    (hG_mem a).integrable_norm_pow (by decide)
  refine ⟨⟨hG_mem, ?_⟩, ?_⟩
  · filter_upwards [hg.2] with k hk
    change Screen k (w k • g k)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact screen_smul _ hk
  · change normAmp G ≤ M * normAmp F
    apply le_of_sq_le_sq _ (mul_nonneg hM (Real.sqrt_nonneg _))
    change normAmp G ^ 2 ≤ (M * normAmp F) ^ 2
    rw [mul_pow, normAmp_componentwise hG_mem, normAmp_componentwise (z := F) hf'.1]
    calc
      _ ≤ ∑ a, lpNorm (V a) 2 volume ^ 2 := by
        have hG₂ (a : Component) := lpNorm_two_sq_complex (hG_mem a).aestronglyMeasurable
        have hV₂ (a : Component) := lpNorm_two_sq_complex (hV a).1.aestronglyMeasurable
        simp only [hG₂, hV₂]
        rw [← integral_finsetSum _ (fun a _ => hG_sq a),
          ← integral_finsetSum _ (fun a _ => hV_sq a)]
        exact integral_mono_ae (integrable_finsetSum _ (fun a _ => hG_sq a)) hV_sum hcontract
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ =>
          (pow_le_pow_left₀ lpNorm_nonneg (hV a).2 2).trans_eq (mul_pow _ _ _)

end QG.Scalar.Fields
