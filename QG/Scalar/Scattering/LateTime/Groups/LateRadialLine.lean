import QG.Scalar.Scattering.LateTime.Groups.LateBoxSection
import QG.Scalar.Scattering.LateTime.Waves.LateWave
import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand

/-! A physical log-mass line. The mass and leg margins are only used
where the coefficient is nonzero. This also controls derivatives at the
boundary of its support. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {ϑ : Cutoff} {m n : ℕ} {k : Shell n} {v : Space3} {q : Shell (2+m)}
    {δ D : ℝ} {f : ℝ → ℂ}

structure LateRadialLine (ϑ : Cutoff) {m n : ℕ} (k : Shell n) (v : Space3)
    (q : Shell (2+m)) (δ D : ℝ) (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 f
  support : ∀ y, f y ≠ 0 → ‖k‖ ≤ 1 ∧ (momentumAt ϑ v y).1 ≤ 1 ∧ δ ≤ massAt ϑ y ∧
    ∀ l, δ ≤ ‖shellAt q (massAt ϑ y) (momentumAt ϑ v y) l‖
  bound : ∀ y, ‖f y‖ ≤ D ∧ ‖deriv f y‖ ≤ D

namespace LateRadialLine

theorem box (h : LateRadialLine ϑ k v q δ D f) :
    ContDiff ℝ 1 f ∧ ∀ y, (f y ≠ 0 → ‖k‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ massAt ϑ y ∈ Icc δ 1) ∧
      ‖f y‖ ≤ D ∧ ‖deriv f y‖ ≤ D := by
  refine ⟨h.smooth,fun y => ⟨fun hne => ?_,h.bound y⟩⟩
  obtain ⟨hk,hP,hm,_⟩ := h.support y hne
  have h₀ := momentumAt_future ϑ v y
  refine ⟨hk,h₀.le.trans hP,hm,?_⟩
  rw [← invariantMass_momentumAt ϑ v y]
  exact (mass_le_lab_energy (momentumAt ϑ v y) h₀).trans hP

theorem weaken (h : LateRadialLine ϑ k v q δ D f) {δ' D' : ℝ} (hδ : δ' ≤ δ) (hD : D ≤ D') :
    LateRadialLine ϑ k v q δ' D' f := by
  refine ⟨h.smooth,fun y hy => ?_,fun y => ⟨(h.bound y).1.trans hD,(h.bound y).2.trans hD⟩⟩
  obtain ⟨hk,hP,hm,hl⟩ := h.support y hy
  exact ⟨hk,hP,hδ.trans hm,fun i => hδ.trans (hl i)⟩

private theorem derivative_bound (h : ContDiff ℝ 1 f) (hD : 0 ≤ D)
    (hbound : ∀ y, f y ≠ 0 → ‖deriv f y‖ ≤ D) (y : ℝ) : ‖deriv f y‖ ≤ D := by
  by_cases hy : y ∈ tsupport f
  · exact closure_minimal (s := Function.support f) (t := {x | ‖deriv f x‖ ≤ D})
      (fun u hu => hbound u hu)
      (isClosed_le (contDiff_one_iff_deriv.mp h).2.norm continuous_const) hy
  rw [deriv_of_notMem_tsupport hy,norm_zero]
  exact hD

/-- A coefficient needs bounds only on the nonzero input, even if its
values grow outside the timelike box. -/
theorem mul_supported (h : LateRadialLine ϑ k v q δ D f) {g : ℝ → ℂ} {C : ℝ}
    (hg : ∀ y ∈ tsupport f, ContDiffAt ℝ 1 g y) (hC : 0 ≤ C)
    (hb : ∀ y, f y ≠ 0 → ‖g y‖ ≤ C ∧ ‖deriv g y‖ ≤ C) :
    LateRadialLine ϑ k v q δ (2*C*D) (fun y => g y * f y) := by
  have hd := (norm_nonneg _).trans (h.bound 0).1
  have hne (y : ℝ) (hy : g y * f y ≠ 0) : f y ≠ 0 := right_ne_zero_of_mul hy
  have hs : ContDiff ℝ 1 (fun y => g y * f y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport f
    · exact (hg y hy).mul h.smooth.contDiffAt
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
    rw [hx,Pi.zero_apply,mul_zero]
  refine ⟨hs, fun y hy => h.support y (hne y hy),fun y => ⟨?_,?_⟩⟩
  · by_cases hy : f y = 0
    · rw [hy,mul_zero,norm_zero]
      positivity
    rw [norm_mul]
    exact (mul_le_mul (hb y hy).1 (h.bound y).1 (norm_nonneg _) hC).trans
      (by linarith only [mul_nonneg hC hd])
  apply derivative_bound hs (by positivity) _ y
  intro z hz
  obtain ⟨h₁,h₂⟩ := hb z (hne z hz)
  have hgz := hg z (subset_tsupport f (hne z hz))
  rw [deriv_fun_mul (hgz.differentiableAt (by norm_num)) (h.smooth.differentiable (by norm_num) z)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h₂ (h.bound z).1 (norm_nonneg _) hC)
    (mul_le_mul h₁ (h.bound z).2 (norm_nonneg _) hC)).trans_eq (by ring)

theorem mul (h : LateRadialLine ϑ k v q δ D f) {g : ℝ → ℂ} {C : ℝ}
    (hg : ContDiff ℝ 1 g) (hC : 0 ≤ C)
    (hb : ∀ y, f y ≠ 0 → ‖g y‖ ≤ C ∧ ‖deriv g y‖ ≤ C) :
    LateRadialLine ϑ k v q δ (2*C*D) (fun y => g y * f y) :=
  h.mul_supported (fun _ _ => hg.contDiffAt) hC hb

theorem sum {ι : Type*} [Fintype ι] {g : ι → ℝ → ℂ}
    (h : ∀ i, LateRadialLine ϑ k v q δ D (g i)) :
    LateRadialLine ϑ k v q δ (Fintype.card ι * D) (fun y => ∑ i, g i y) := by
  refine ⟨ContDiff.sum (fun i _ => (h i).smooth),fun y hy => ?_,fun y => ?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact (h i).support y hi
  have hv (i : ι) (_ : i ∈ Finset.univ) :
      HasDerivAt (g i) (deriv (g i) y) y :=
    ((h i).smooth.differentiable (by norm_num) y).hasDerivAt
  rw [(HasDerivAt.fun_sum hv).deriv]
  have he : (∑ _ : ι, D) = Fintype.card ι * D := by simp
  rw [← he]
  exact ⟨(norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ((h i).bound y).1),
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ((h i).bound y).2)⟩

end LateRadialLine

end QG.Scalar.Scattering
