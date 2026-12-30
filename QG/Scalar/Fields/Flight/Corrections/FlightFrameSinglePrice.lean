import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphPrice

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private normAmp_componentwise from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

theorem flight_frame_single_price {f g : Amp} (hg : Amplitude g)
    {u v : FourierLp} {i j : Component}
    (hu : ⇑u =ᵐ[volume] fun k => f k j)
    (hv : ∀ᵐ k ∂volume, g k = radialMeshFibreProjection k (Pi.single i (v k)))
    {w w' : Space3 → ℝ} (hw' : Measurable w') (hf : Amplitude (weightedAmp f w))
    {M : ℝ} (hM : 0 ≤ M)
    (h : MemLp (fun k => w k • u k) 2 volume →
      MemLp (fun k => w' k • v k) 2 volume ∧
      lpNorm (fun k => w' k • v k) 2 volume ≤ M * lpNorm (fun k => w k • u k) 2 volume) :
    Amplitude (weightedAmp g w') ∧ normAmp (weightedAmp g w') ≤ M * normAmp (weightedAmp f w) := by
  let F := weightedAmp f w
  let G := weightedAmp g w'
  let U (k : Space3) := w k • u k
  let V (k : Space3) := w' k • v k
  have hU : U =ᵐ[volume] fun k => F k j :=
    hu.mono fun k hk => congrArg (w k • ·) hk
  obtain ⟨hV, hVBound⟩ := h ((hf.1 j).ae_eq hU.symm)
  have hUNorm : lpNorm U 2 volume = lpNorm (fun k => F k j) 2 volume :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae hU)
  have hcontract : ∀ᵐ k ∂volume, (∑ a, ‖G k a‖ ^ 2) ≤ ‖V k‖ ^ 2 := by
    filter_upwards [hv] with k hk
    simp only [G, V, weightedAmp, hk, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      _ ≤ ∑ a, ‖(Pi.single i (v k) : Fibre) a‖ ^ 2 :=
        radialMeshFibreProjection_sum_norm_sq_le k (Pi.single i (v k))
      _ = ‖v k‖ ^ 2 := by
        classical
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro a _ ha
          simp only [Pi.single_eq_of_ne ha, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        · simp
  have hV_sq : Integrable (fun k => ‖V k‖ ^ 2) volume :=
    hV.integrable_norm_pow (by decide)
  have hG_mem (a : Component) : MemLp (fun k => G k a) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun k => G k a) volume :=
      hw'.aestronglyMeasurable.smul (hg.1 a).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
    refine hV_sq.mono' (hmeas.norm.pow 2) ?_
    filter_upwards [hcontract] with k hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (fun b _ => sq_nonneg ‖G k b‖) (Finset.mem_univ a)).trans hk
  refine ⟨⟨hG_mem, ?_⟩, ?_⟩
  · filter_upwards [hg.2] with k hk
    change Screen k (w' k • g k)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact screen_smul _ hk
  · change normAmp G ≤ M * normAmp F
    apply le_of_sq_le_sq _ (mul_nonneg hM (Real.sqrt_nonneg _))
    have hInput : lpNorm (fun k => F k j) 2 volume ^ 2 ≤ normAmp F ^ 2 := by
      rw [normAmp_componentwise (z := F) hf.1]
      exact Finset.single_le_sum (fun a _ => sq_nonneg (lpNorm (fun k => F k a) 2 volume))
        (Finset.mem_univ j)
    calc
      normAmp G ^ 2 = ∑ a, lpNorm (fun k => G k a) 2 volume ^ 2 :=
        normAmp_componentwise hG_mem
      _ ≤ lpNorm V 2 volume ^ 2 := by
        have hG_sq (a : Component) : Integrable (fun k => ‖G k a‖ ^ 2) volume :=
          (hG_mem a).integrable_norm_pow (by decide)
        have hG₂ (a : Component) := lpNorm_two_sq_complex (hG_mem a).aestronglyMeasurable
        have hV₂ : lpNorm V 2 volume ^ 2 = ∫ k, ‖V k‖ ^ 2 :=
          lpNorm_two_sq_complex hV.aestronglyMeasurable
        simp only [hG₂, hV₂]
        rw [← integral_finsetSum _ (fun a _ => hG_sq a)]
        exact integral_mono_ae (integrable_finsetSum _ (fun a _ => hG_sq a)) hV_sq hcontract
      _ ≤ (M * lpNorm (fun k => F k j) 2 volume) ^ 2 :=
        pow_le_pow_left₀ lpNorm_nonneg (hVBound.trans_eq (congrArg (M * ·) hUNorm)) 2
      _ ≤ (M * normAmp F) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left hInput (sq_nonneg M)

end QG.Scalar.Fields
