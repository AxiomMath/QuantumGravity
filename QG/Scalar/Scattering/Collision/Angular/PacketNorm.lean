import QG.Scalar.Scattering.SoftLimits.Packets.Dilation
import QG.Scalar.Scattering.Radial.Injections

/-! Exact orthogonality and scale invariance for the actual particle injections. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} (p : Packets x) {r s : ℕ}

theorem inject_inner {u v : Sector r}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    ⟪p.inject r u, p.inject r v⟫_ℂ =
      sectorInner (symmetrize (cartesian c u)) (symmetrize (cartesian c v)) := by
  rw [← (x.F.inner _ _).tsum_eq, tsum_eq_single r]
  · exact Boson.sectorInner_congr (p.same r u hu) (p.same r v hv)
  · intro n hn
    rw [Boson.sectorInner_congr (p.others r u hu n hn.symm) (p.others r v hv n hn.symm)]
    simp [sectorInner]

theorem inject_orthogonal {u : Sector r} {v : Sector s}
    (hrs : r ≠ s) (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    ⟪p.inject r u, p.inject s v⟫_ℂ = 0 := by
  rw [← (x.F.inner _ _).tsum_eq]
  rw [← tsum_zero (α := ℂ) (β := ℕ)]
  apply tsum_congr
  intro n
  by_cases hn : r = n
  · rw [Boson.sectorInner_congr (Filter.EventuallyEq.rfl)
      (p.others s v hv n (hn ▸ hrs.symm))]
    simp [sectorInner]
  · rw [Boson.sectorInner_congr (p.others r u hu n hn) (Filter.EventuallyEq.rfl)]
    simp [sectorInner]

theorem inject_rescale (a : ℝ) (ha : 0 < a) {u : Sector r} (hu : Ordered (cartesian c u)) :
    ‖p.inject r (rescalePacket a u)‖ = ‖p.inject r u‖ := by
  have h := ordered_rescale c a ha u hu
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have heq : ⟪p.inject r (rescalePacket a u), p.inject r (rescalePacket a u)⟫_ℂ =
      ⟪p.inject r u, p.inject r u⟫_ℂ := by
    rw [inject_inner p h h, sectorInner_rescale c a ha u, inject_inner p hu hu]
  simp only [inner_self_eq_norm_sq_to_K] at heq
  exact_mod_cast heq

theorem inject_scale_norm (a : ℝ) (ha : 0 < a) {u : Sector r}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c (a • u))) :
    ‖p.inject r (a • u)‖ = a * ‖p.inject r u‖ := by
  have hsym : symmetrize (cartesian c (a • u)) = a • symmetrize (cartesian c u) := by
    funext k i
    simp only [symmetrize, cartesian, Pi.smul_apply, Complex.real_smul,
      mul_div_assoc, ← Finset.mul_sum]
  have heq := inject_inner p hv hv
  rw [hsym] at heq
  have hscale (f : Sector r) : sectorInner (a • f) (a • f) = (a : ℂ)^2 * sectorInner f f := by
    rw [sectorInner, sectorInner, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun k => ?_
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  rw [hscale, ← inject_inner p hu hu] at heq
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha.le (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [inner_self_eq_norm_sq_to_K] at heq
  apply Complex.ofReal_injective
  push_cast
  exact heq

end QG.Scalar.Scattering
