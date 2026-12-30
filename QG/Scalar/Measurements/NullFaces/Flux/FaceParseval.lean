import QG.Scalar.Measurements.Area.Focusing.AngularGreen
import QG.Scalar.Measurements.Area.Multipoles.SolidHarmonicBasis

/-! The polynomial angular multiplier in the canonical real mode pairing. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Geometry QG.Scalar.Barriers
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

local instance faceParsevalFiniteSolid : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance faceParsevalCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem angularLaplace_smooth {f : Function3} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (angularLaplace f) := by
  refine contDiff_infty.mpr fun m => ?_
  have hp (i : Axis) := partialD_smooth (m := m + 1) (contDiff_infty.mp hf (m + 1 + 1)) i
  have hpp (i j : Axis) := partialD_smooth (m := m) (hp i) j
  have hcoord (i : Axis) : ContDiff ℝ m (fun x : Space3 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  unfold angularLaplace grad2
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hcoord i).mul (hcoord j)).mul (hpp i j)).sub
      (ContDiff.sum fun i _ => hpp i i)).add
    (contDiff_const.mul (ContDiff.sum fun i _ => (hcoord i).mul ((hp i).of_le (by simp))))

private theorem angularLaplace_iterate_smooth {f : Function3} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ ((angularLaplace^[k]) f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact angularLaplace_smooth ih

theorem applyAngularPoly_smooth (P : Polynomial ℝ) {f : Function3} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (applyAngularPoly P f) :=
  ContDiff.sum fun k _ => contDiff_const.mul (angularLaplace_iterate_smooth hf k)

/-- The canonical scalar harmonic coefficient, before inserting the face multiplier. -/
def solidCoefficient (f : Function3) (i : SolidHarmonicIndex) : ℝ :=
  ∫ n : Angle, f n.val * modes.Y i.1 i.2 n.val ∂solid

private theorem angularLaplace_coefficient {f : Function3} (hf : ContDiff ℝ 2 f)
    (i : SolidHarmonicIndex) :
    solidCoefficient (angularLaplace f) i = (i.1 : ℝ) * (i.1 + 1) * solidCoefficient f i := by
  unfold solidCoefficient
  rw [← angularLaplace_solid_adjoint hf (modes.smooth i.1 i.2 2), ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    dsimp only
    rw [angularLaplace_modes]
    ring

private theorem angularLaplace_iterate_coefficient {f : Function3} (hf : ContDiff ℝ ∞ f)
    (i : SolidHarmonicIndex) (k : ℕ) :
    solidCoefficient ((angularLaplace^[k]) f) i =
      ((i.1 : ℝ) * (i.1 + 1)) ^ k * solidCoefficient f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', angularLaplace_coefficient
        (contDiff_infty.mp (angularLaplace_iterate_smooth hf k) 2), ih, pow_succ']
    ring

/-- The polynomial in the local ambient differential formula has the same
canonical coefficients as multiplying each mode by its spectral value. -/
theorem applyAngularPoly_coefficient (P : Polynomial ℝ) {f : Function3} (hf : ContDiff ℝ ∞ f)
    (i : SolidHarmonicIndex) :
    solidCoefficient (applyAngularPoly P f) i =
      P.eval ((i.1 : ℝ) * (i.1 + 1)) * solidCoefficient f i := by
  have hi (k : ℕ) :
      Integrable (fun n : Angle =>
        P.coeff k * ((angularLaplace^[k]) f) n.val * modes.Y i.1 i.2 n.val) solid := by
    have hc : Continuous (fun n : Angle =>
        P.coeff k * ((angularLaplace^[k]) f) n.val * modes.Y i.1 i.2 n.val) :=
      (continuous_const.mul ((angularLaplace_iterate_smooth hf k).continuous.comp
        continuous_subtype_val)).mul ((modes.smooth i.1 i.2 0).continuous.comp continuous_subtype_val)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold solidCoefficient applyAngularPoly
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => hi k), Polynomial.eval_eq_sum, Polynomial.sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_assoc, integral_const_mul]
  change P.coeff k * solidCoefficient ((angularLaplace^[k]) f) i = _
  rw [angularLaplace_iterate_coefficient hf]
  rfl

/-- Parseval with the actual solid-angle measure, a smooth angular
multiplier input, and an arbitrary continuous test. The series converges
absolutely as a real Hilbert coefficient pairing. -/
theorem solidAngularPoly_hasSum (P : Polynomial ℝ) {f g : Function3}
    (hf : Continuous f) (hg : ContDiff ℝ ∞ g) :
    HasSum (fun i : SolidHarmonicIndex =>
      solidCoefficient f i *
        (P.eval ((i.1 : ℝ) * (i.1 + 1)) * solidCoefficient g i))
      (∫ n : Angle, f n.val * applyAngularPoly P g n.val ∂solid) := by
  let F : C(Angle, ℝ) := ⟨fun n => f n.val, hf.comp continuous_subtype_val⟩
  let G : C(Angle, ℝ) := ⟨fun n => applyAngularPoly P g n.val,
    (applyAngularPoly_smooth P hg).continuous.comp continuous_subtype_val⟩
  let u := ContinuousMap.toLp 2 solid ℝ F
  let v := ContinuousMap.toLp 2 solid ℝ G
  have hs := solidHarmonicHilbertBasis.hasSum_inner_mul_inner u v
  have hu (i : SolidHarmonicIndex) : ⟪u, solidHarmonicHilbertBasis i⟫_ℝ = solidCoefficient f i := by
    rw [solidHarmonicHilbertBasis_apply]
    exact solid_inner_toLp _ _
  have hv (i : SolidHarmonicIndex) :
      ⟪solidHarmonicHilbertBasis i, v⟫_ℝ =
        P.eval ((i.1 : ℝ) * (i.1 + 1)) * solidCoefficient g i := by
    rw [real_inner_comm v, solidHarmonicHilbertBasis_apply]
    exact (solid_inner_toLp _ _).trans (applyAngularPoly_coefficient P hg i)
  have hp : ⟪u, v⟫_ℝ = ∫ n : Angle, f n.val * applyAngularPoly P g n.val ∂solid :=
    solid_inner_toLp _ _
  simpa only [hu, hv, hp] using hs

end QG.Scalar.Laboratory
