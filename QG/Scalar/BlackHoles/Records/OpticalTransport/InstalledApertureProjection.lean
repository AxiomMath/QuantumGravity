import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureProjectionError
import QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy

/-! The aperture defect controls the projection in the basis of the
supplied physical optics. -/

noncomputable section
open MeasureTheory Filter
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {R : ℝ} {a : Aperture d R}

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

open private opticsLp opticsLp_basis opticsLp_ae opticsLp_inner from
  QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy
open private thresholdProjection_error from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureProjectionError

/-- The exact finite radial orthogonal projection of the installed optics. -/
def opticsProjection (O : Optics a) (v : WaveL2) : WaveL2 :=
  ∑ j : Fin O.n, ⟪opticsLp O (ket j), v⟫_ℂ • opticsLp O (ket j)

private theorem opticsProjection_eq (O : Optics a) (v : WaveL2) :
    opticsProjection O v = apertureSpanProjection (fun j => opticsLp O (ket j)) v := by
  let e := fun j : Fin O.n => opticsLp O (ket j)
  let V := Submodule.span ℂ (Set.range e)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  change opticsProjection O v = V.starProjection v
  have he : Orthonormal ℂ e := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hn := opticsLp_inner O (ket i) (ket i)
      have hket := (EuclideanSpace.basisFun (Fin O.n) ℂ).orthonormal.1 i
      change ‖ket i‖ = 1 at hket
      have hh := congrArg Complex.re hn
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, ← RCLike.re_to_complex,
        inner_self_eq_norm_sq, hket] at hh
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hh
    · exact (opticsLp_inner O _ _).trans ((EuclideanSpace.basisFun (Fin O.n) ℂ).orthonormal.2 hij)
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact V.sum_mem fun j _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  · rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction (p := fun y _ => ⟪y, v - opticsProjection O v⟫_ℂ = 0)
      ?_ (by simp) ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      rw [inner_sub_right, sub_eq_zero, opticsProjection, inner_sum]
      symm
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he.1 j]
        simp only [RCLike.ofReal_eq_complex_ofReal, one_pow, Complex.ofReal_one, mul_one]
        rfl
      · intro i _ hij
        rw [inner_smul_right, he.2 hij.symm, mul_zero]
      · simp
    · intro b c _ _ hb hc
      rw [inner_add_left, hb, hc, add_zero]
    · intro z w _ hw
      rw [inner_smul_left, hw, mul_zero]

/-- Bound the discarded component of any square-integrable wave for the
original supplied aperture, with the basis used in `projected`. -/
theorem opticsProjection_error (O : Optics a) (hR : 0 < R) (v : WaveL2) :
    ‖v - opticsProjection O v‖ ≤ 2 * ‖v - apertureOperator a v‖ := by
  let e := fun j : Fin O.n => opticsLp O (ket j)
  have hE (j : Fin O.n) : ∃ r : ℝ, apertureOperator a (e j) = (r : ℂ) • e j := by
    obtain ⟨r, _, hr⟩ := O.eigen j
    refine ⟨r, Lp.ext ?_⟩
    have h₁ := apertureOperator_apply_ae a hR (e j)
    have h₂ : (e j : Wave) =ᵐ[volume] O.V (ket j) := opticsLp_ae O _
    rw [aperture_congr_ae a h₂] at h₁
    refine h₁.trans (hr.trans ((Lp.coeFn_smul (r : ℂ) (e j)).trans ?_).symm)
    rw [← algebraMap_smul ℂ r]
    exact h₂.const_smul _
  have hFull (v : WaveL2) (r : ℝ) (hr : (1 : ℝ) / 2 ≤ r)
      (hEig : apertureOperator a v = (r : ℂ) • v) : v ∈ Submodule.span ℂ (Set.range e) := by
    have heq := (apertureOperator_apply_ae a hR v).symm
    rw [hEig] at heq
    have h₁ := heq.trans (Lp.coeFn_smul (r : ℂ) v)
    change aperture a v =ᵐ[volume] (algebraMap ℝ ℂ r) • (v : Wave) at h₁
    rw [algebraMap_smul ℂ r] at h₁
    obtain ⟨u, hu⟩ := O.all v (Lp.memLp v) r hr h₁
    have hrep : opticsLp O u = v := Lp.ext ((opticsLp_ae O u).trans hu)
    rw [← hrep, opticsLp_basis]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hT : (apertureOperator a).IsPositive := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mp
    change 0 ≤ star (apertureSpatialRestriction a) * apertureSpatialRestriction a
    exact star_mul_self_nonneg _
  have h := thresholdProjection_error (apertureOperator_isCompactOperator a) hT e hE
    (by norm_num : (0 : ℝ) < 1 / 2) hFull v
  rw [opticsProjection_eq]
  linarith

end QG.Scalar.Records
