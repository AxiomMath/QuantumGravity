import QG.Scalar.Measurements.Area.LowBlock.OrbitPolynomial
import QG.Scalar.Measurements.Area.LowBlock.Sampling
import QG.Boson.Removal.Pair.Plane

/-! A finite tensor of coefficients suffices for the entire angular
output of each scalar-marked radial test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel ScalarModel.BH ScalarModel.Null Barriers Boson.Removal
open private polarPoint polarPoint_measurePreserving from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

set_option maxHeartbeats 1100000

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

private abbrev Slice := Ioi (0 : ℝ) × Space3
private def sliceMeasure : Measure Slice := (Measure.volumeIoiPow 2).prod volume
private def slicePoint (n : Angle) (p : Slice) : MomentumPair := (p.1.val • n.val,p.2)

private theorem slices_preserving :
    MeasurePreserving (Function.uncurry slicePoint) (solid.prod sliceMeasure) volume :=
  (polarPoint_measurePreserving.prod (MeasurePreserving.id (volume : Measure Space3))).comp
    ((measurePreserving_prodAssoc solid (Measure.volumeIoiPow 2) (volume : Measure Space3)).symm
      MeasurableEquiv.prodAssoc)

private def swing (n : Angle) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  (ℝ ∙ (axis 0 - n.val))ᗮ.reflection

private theorem swing_axis (n : Angle) : swing n (axis 0) = n.val := by
  refine Submodule.reflection_sub ?_
  rw [mem_sphere_zero_iff_norm.mp n.property]
  simp [axis]

private def spinSlice (n : Angle) (p : Slice) : Slice := (p.1,swing n p.2)

private theorem spinSlice_preserving (n : Angle) :
    MeasurePreserving (spinSlice n) sliceMeasure sliceMeasure :=
  (MeasurePreserving.id (Measure.volumeIoiPow 2)).prod (swing n).measurePreserving

private theorem preserving_integral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} (hp : MeasurePreserving T μ ν)
    {F : Y → ℂ} (hf : Integrable F ν) : (∫ x, F (T x) ∂μ) = ∫ y, F y ∂ν := by
  have h := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hp.map_eq] at h
  exact h.symm

def angleSamples (d M : ℕ) (n : Angle) := rotationValues d M (swing n)

theorem orbit_integral {d M : ℕ} {F : MomentumPair → ℂ} (hf : Integrable F)
    (h : ∀ x y : Space3, ∃ A : RotationValues d M →ₗ[ℝ] ℂ, ∀ J : Space3 ≃ₗᵢ[ℝ] Space3,
      F (J x,J y) = A (rotationValues d M J)) :
    ∃ A : RotationValues d M →ₗ[ℝ] ℂ, ∀ (g : Angle → ℂ) (H : MomentumPair → ℂ),
      Integrable H → (∀ (r : ℝ), 0 < r → ∀ n : Angle, ∀ y : Space3,
        H (r • n.val,y) = F (r • n.val,y) * g n) →
      Integrable (fun n => A (angleSamples d M n) * g n) solid ∧
      (∫ p, H p) = ∫ n, A (angleSamples d M n) * g n ∂solid := by
  let : SigmaFinite sliceMeasure := by unfold sliceMeasure; infer_instance
  let S (n : Angle) (p : Slice) := F (slicePoint n p)
  let T (n : Angle) (p : Slice) := S n (spinSlice n p)
  have hi : ∀ᵐ n ∂solid, Integrable (S n) sliceMeasure :=
    (slices_preserving.integrable_comp_of_integrable hf).prod_right_ae
  have hi' : ∀ᵐ n ∂solid, Integrable (T n) sliceMeasure := by
    filter_upwards [hi] with n hn
    exact (spinSlice_preserving n).integrable_comp_of_integrable hn
  have he (p : Slice) : ∃ A : RotationValues d M →ₗ[ℝ] ℂ, ∀ n, T n p = A (angleSamples d M n) := by
    obtain ⟨A,hA⟩ := h (p.1.val • axis 0) p.2
    refine ⟨A,fun n => ?_⟩
    simpa only [map_smul,swing_axis] using! hA (swing n)
  obtain ⟨A,hA⟩ := integral_factor_ae (angleSamples d M) T hi' he
  refine ⟨A,fun g H hH hE => ?_⟩
  have hm := slices_preserving.integrable_comp_of_integrable hH
  have hval : (fun n => ∫ p, H (slicePoint n p) ∂sliceMeasure) =ᵐ[solid]
      fun n => A (angleSamples d M n) * g n := by
    filter_upwards [hi,hA] with n hn ha
    have hEq : (fun p => H (slicePoint n p)) = fun p => S n p * g n :=
      funext fun p => hE p.1.val p.1.property n p.2
    rw [hEq,integral_mul_const,← ha]
    exact congrArg (· * g n) (preserving_integral (spinSlice_preserving n) hn).symm
  refine ⟨hm.integral_prod_left.congr hval,?_⟩
  rw [← preserving_integral slices_preserving hH]
  exact (integral_prod _ hm).trans (integral_congr_ae hval)

end QG.Scalar.Measurements.Area.LowBlock
