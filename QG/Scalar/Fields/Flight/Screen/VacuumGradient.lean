import QG.Scalar.Geometry.Dirichlet.PhaseRiesz
import QG.Scalar.Geometry.Normalization.WeakSlope
import Mathlib.Analysis.Analytic.Within

/-! The derivative of the canonical Fourier gradient on the vacuum's physical directions. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow Boson
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem l2_limit_unique {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → Amp} {v w : Amp}
    (hv : L2Limit l f v) (hw : L2Limit l f w) : v =ᵐ[volume] w := by
  have toLp {u : Amp} (h : L2Limit l f u) :
      Tendsto (fun b => ampLp (f b)) l (𝓝 (ampLp u)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine h.2.2.congr' (h.2.1.mono fun b hb => ?_)
    change normAmp (f b - u) = dist (ampLp (f b)) (ampLp u)
    rw [dist_eq_norm, ← ampLp_sub hb h.1, ampLp_norm (amplitude_sub hb h.1)]
  have he := tendsto_nhds_unique (toLp hv) (toLp hw)
  have hrep := frameRep_ampLp hv.1
  rw [he] at hrep
  exact hrep.symm.trans (frameRep_ampLp hw.1)

variable {c : Constants} {C : Chart c}

/-- The gradient extends analytically at zero in the Fourier coordinates,
and its differential is the identity on the physical order-two subspace. -/
theorem vacuum_gradient_extension (e : Canonical.Evolution C) :
    ∃ G : Phase → Phase, AnalyticAt ℝ G 0 ∧
      (∀ y, inBall e.radius y → G (coordinates 2 y) = coordinates 2 (e.grad y)) ∧
      ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p := by
  let S : Set Phase := coordinates 2 '' {y | inBall e.radius y}
  have hzero : inBall e.radius 0 := ⟨x_zero 2, by simpa using e.positive.1⟩
  have hS₀ : 0 ∈ S := ⟨0, hzero, coordinates_zero _⟩
  obtain ⟨A, hA, hAeq⟩ := e.strongAnalytic.gradient
  obtain ⟨G, _, hAG, hG⟩ := (hA 0 hS₀).exists_analyticAt
  have hG_eq (y : Amp) (hy : inBall e.radius y) :
      G (coordinates 2 y) = coordinates 2 (e.grad y) :=
    (hAG (mem_insert_of_mem _ ⟨y, hy, rfl⟩)).symm.trans (hAeq y hy).2
  refine ⟨G, hG, hG_eq, fun p hp => ?_⟩
  obtain ⟨v, hv, rfl⟩ := freeSpace_realize hp
  let Z (b : ℝ) := b⁻¹ • (e.grad (b • v) - e.grad 0)
  have hball : ∀ᶠ b : ℝ in 𝓝 0, inBall e.radius (b • v) := by
    simpa only [zero_add] using (energy_ray_ball hzero hv)
  have hZ : ∀ᶠ b : ℝ in 𝓝[≠] 0, X 2 (Z b) := by
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds] with b hb
    exact x_smul _ (x_sub (hAeq _ hb).1 (hAeq _ hzero).1)
  let P (b : ℝ) := b • coordinates 2 v
  let D := fderiv ℝ G 0 (coordinates 2 v)
  have hP : HasDerivAt P (coordinates 2 v) 0 := by
    simpa only [P, one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 v)
  have hDeriv : HasDerivAt (G ∘ P) D 0 := by
    have hh : DifferentiableAt ℝ G (P 0) := by
      simpa only [P, zero_smul] using hG.differentiableAt
    simpa only [D, P, zero_smul] using hh.hasFDerivAt.comp_hasDerivAt 0 hP
  have hZlim : Tendsto (fun b : ℝ => coordinates 2 (Z b)) (𝓝[≠] 0) (𝓝 D) := by
    refine hDeriv.tendsto_slope_zero.congr' ?_
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds] with b hb
    simp only [zero_add, Function.comp_apply, P, zero_smul, Z]
    rw [← coordinates_smul b hv, hG_eq _ hb, ← coordinates_zero 2, hG_eq _ hzero,
      coordinates_smul _ (x_sub (hAeq _ hb).1 (hAeq _ hzero).1),
      coordinates_sub (hAeq _ hb).1 (hAeq _ hzero).1]
  have hD : D ∈ freeSpace := freeSpace_closed.mem_of_tendsto hZlim
    (hZ.mono fun _ hz => QG.Scalar.Geometry.Dirichlet.coordinates_mem_freeSpace hz)
  obtain ⟨u, hu, huD⟩ := freeSpace_realize hD
  have hlu : L2Limit (𝓝[≠] 0) Z u :=
    L2Limit_of_coordinates hu hZ (huD ▸ hZlim)
  obtain ⟨w, hw, hb⟩ := (e.slope 0 hzero v hv).2
  simp only [zero_add, xNorm_zero, mul_zero, zero_mul] at hw hb
  have hwv : w =ᵐ[volume] v := by
    have hAmp := amplitude_sub hw.1 (amplitude_norm_of_X hv).1
    exact (norm_eq_zero_ae hAmp (hb.antisymm (Real.sqrt_nonneg _))).mono
      fun k hk => sub_eq_zero.mp hk
  exact huD.symm.trans (Canonical.SmallBranch.coordinates_congr hu hv ((l2_limit_unique hlu hw).trans hwv))

end QG.Scalar.Fields
