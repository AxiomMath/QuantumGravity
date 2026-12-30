import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedRemoval
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Product insertion on the same physical one-label rows as the capped removal. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate TensorProduct

namespace QG.Scalar.Geometry.PhysicalCorrectionLabelProduct
open ScalarModel Boson Boson.Removal
open PhysicalCorrectionCappedRemoval

abbrev OneParticleLabel : Type := Lp ℂ 2 (dm 1)

variable {H : Hilbert} (S : Sectors H)

private def rowWave (x : OneParticleLabel) (v : H.E) (n : ℕ) (p : Modes 1 × Modes n) : ℂ :=
  x p.1 * S.wave n v p.2.1 p.2.2

private theorem row_memLp (x : OneParticleLabel) (v : H.E) (n : ℕ) :
    MemLp (rowWave S x v n) 2 ((dm 1).prod (dm n)) := by
  have ha := Lp.memLp x
  have hb := sector_memLp (S.valid n v)
  apply (memLp_two_iff_integrable_sq_norm
    (ha.aestronglyMeasurable.comp_fst.mul hb.aestronglyMeasurable.comp_snd)).mpr
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using
    (ha.integrable_norm_pow (by decide)).mul_prod (hb.integrable_norm_pow (by decide))

private def row (x : OneParticleLabel) (v : H.E) (n : ℕ) : RemovalFibre n :=
  (row_memLp S x v n).toLp (rowWave S x v n)

private theorem row_ae (x : OneParticleLabel) (v : H.E) (n : ℕ) :
    (row S x v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)] rowWave S x v n :=
  (row_memLp S x v n).coeFn_toLp

private theorem sector_pair_integral (v w : H.E) (n : ℕ) :
    (∫ q : Modes n, star (S.wave n v q.1 q.2) * S.wave n w q.1 q.2 ∂dm n) =
      sectorInner (S.wave n v) (S.wave n w) := by
  have h : Integrable (fun q : Modes n => star (S.wave n v q.1 q.2) * S.wave n w q.1 q.2) (dm n) :=
    (sector_memLp (S.valid n v)).star.integrable_mul (sector_memLp (S.valid n w))
  rw [dm, integral_prod _ h, sectorInner]
  simp only [integral_count]
  rfl

private theorem row_inner (x y : OneParticleLabel) (v w : H.E) (n : ℕ) :
    ⟪row S x v n, row S y w n⟫_ℂ =
      ⟪x, y⟫_ℂ * sectorInner (S.wave n v) (S.wave n w) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← sector_pair_integral S]
  calc
    _ = ∫ p : Modes 1 × Modes n, (star (x p.1) * y p.1) *
        (star (S.wave n v p.2.1 p.2.2) * S.wave n w p.2.1 p.2.2) ∂(dm 1).prod (dm n) := by
      apply integral_congr_ae
      filter_upwards [row_ae S x v n, row_ae S y w n] with p hx hy
      rw [hx, hy]
      simp only [rowWave, RCLike.inner_apply, map_mul, starRingEnd_apply]
      ring
    _ = _ := by
      simp only [RCLike.inner_apply, starRingEnd_apply]
      simpa only [mul_comm (star (_ : ℂ))] using
        (integral_prod_mul (μ := dm 1) (ν := dm n)
          (fun a => star (x a) * y a)
          (fun q => star (S.wave n v q.1 q.2) * S.wave n w q.1 q.2))

/-- Insert one label with the product of its physical wave and the spectator
sector wave, both in the original momentum Lebesgue and spin counting measures. -/
def pure (x : OneParticleLabel) (v : H.E) : RemovalSpace :=
  ⟨row S x v, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have h := Complex.hasSum_re ((S.inner v v).mul_left ⟪x, x⟫_ℂ)
    apply h.summable.congr
    intro n
    rw [← row_inner S]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  ⟩

theorem pure_ae (x : OneParticleLabel) (v : H.E) (n : ℕ) :
    (pure S x v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      fun p => x p.1 * S.wave n v p.2.1 p.2.2 :=
  row_ae S x v n

theorem pure_inner (x y : OneParticleLabel) (v w : H.E) :
    ⟪pure S x v, pure S y w⟫_ℂ = ⟪x, y⟫_ℂ * ⟪v, w⟫_ℂ :=
  (lp.hasSum_inner (𝕜 := ℂ) (pure S x v) (pure S y w)).unique
    (((S.inner v w).mul_left ⟪x, y⟫_ℂ).congr_fun fun n => row_inner S x y v w n)

theorem pure_norm (x : OneParticleLabel) (v : H.E) : ‖pure S x v‖ = ‖x‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ), pure_inner,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  norm_cast

private def pureLinear : OneParticleLabel →ₗ[ℂ] H.E →ₗ[ℂ] RemovalSpace :=
  LinearMap.mk₂ ℂ (pure S)
    (fun x y v => by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, pure_inner]
      ring)
    (fun c x v => by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, pure_inner]
      ring)
    (fun x v w => by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, pure_inner]
      ring)
    (fun c x v => by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, pure_inner]
      ring)

/-- The physical insertion is jointly continuous, with no label-count factor. -/
def insertLabel : OneParticleLabel →L[ℂ] H.E →L[ℂ] RemovalSpace :=
  (pureLinear S).mkContinuous₂ 1 fun x v => by simpa [pureLinear] using (pure_norm S x v).le

@[simp] theorem insertLabel_apply (x : OneParticleLabel) (v : H.E) :
    insertLabel S x v = pure S x v := rfl

end QG.Scalar.Geometry.PhysicalCorrectionLabelProduct
