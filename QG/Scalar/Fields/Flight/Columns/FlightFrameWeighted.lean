import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

theorem flight_frame_weighted {f g z : Amp} (hg : Amplitude g) (hz : Amplitude z)
    (he : ∀ᵐ k ∂volume, g k = radialMeshFibreProjection k (f k))
    {w : Space3 → ℝ} (hw : Measurable w) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a, let u := fun k => w k • (f k a - z k a)
      MemLp u 2 volume ∧ (∫ k, ‖u k‖^2) ≤ ε^2) :
    Amplitude (weightedAmp (g-z) w) ∧
      normAmp (weightedAmp (g-z) w) ≤ Real.sqrt (Fintype.card Component) * ε := by

  let D := weightedAmp (g-z) w
  let Q (k : Space3) : Fibre := fun a => w k • (f k a - z k a)
  have hDiff : Amplitude (g-z) := amplitude_sub hg hz
  have hProj : ∀ᵐ k ∂volume, D k = radialMeshFibreProjection k (Q k) := by
    filter_upwards [he, hz.2, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with
      k hkg hScreen hk
    have hFix : radialMeshFibreProjection k (z k) = z k :=
      radialMeshFibreProjection_eq_of_screen hk hScreen
    funext a
    change (w k : ℂ) * (g k a - z k a) =
      radialMeshFibreProjection k (fun b => (w k : ℂ) * (f k b - z k b)) a
    rw [hkg, ← congrFun hFix a]
    simp only [radialMeshFibreProjection, mul_sub, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  have hBound : ∀ᵐ k ∂volume, (∑ a, ‖D k a‖ ^ 2) ≤ ∑ a, ‖Q k a‖ ^ 2 := by
    filter_upwards [hProj] with k hk
    rw [hk]
    exact radialMeshFibreProjection_sum_norm_sq_le k (Q k)
  have hQInt (a : Component) : Integrable (fun k => ‖Q k a‖ ^ 2) :=
    (h a).1.integrable_norm_pow (by decide)
  have hQSum : Integrable (fun k => ∑ a, ‖Q k a‖ ^ 2) :=
    integrable_finsetSum _ fun a _ => hQInt a
  have hDM (a : Component) : AEStronglyMeasurable (fun k => D k a) volume :=
    hw.aestronglyMeasurable.smul (hDiff.1 a).aestronglyMeasurable
  have hDInt (a : Component) : Integrable (fun k => ‖D k a‖ ^ 2) := by
    refine hQSum.mono' ((hDM a).norm.pow 2) ?_
    filter_upwards [hBound] with k hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (fun b _ => sq_nonneg ‖D k b‖) (Finset.mem_univ a)).trans hk
  have hDA : Amplitude D := by
    refine ⟨fun a => (memLp_two_iff_integrable_sq_norm (hDM a)).2 (hDInt a), ?_⟩
    filter_upwards [hDiff.2] with k hk
    exact screen_smul (w k : ℂ) hk
  have hPair : pairAmp D D = ((∫ k, ∑ a, ‖D k a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pairAmp, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    exact integral_complex_ofReal
  refine ⟨hDA, ?_⟩
  change normAmp D ≤ _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hε)
  rw [normAmp, hPair, Complex.ofReal_re, Real.sq_sqrt (integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∫ k, ∑ a, ‖Q k a‖ ^ 2 :=
      integral_mono_ae (integrable_finsetSum _ (fun a _ => hDInt a)) hQSum hBound
    _ = ∑ a, ∫ k, ‖Q k a‖ ^ 2 := integral_finsetSum _ fun a _ => hQInt a
    _ ≤ ∑ _a : Component, ε ^ 2 := Finset.sum_le_sum fun a _ => (h a).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QG.Scalar.Fields
