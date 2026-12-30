import QG.Scalar.Scattering.Radial.SoftRadialStep
import Mathlib.Topology.MetricSpace.Thickening

/-! Common radial steps preserve timelikeness, with a uniform margin on compact families. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates

private theorem invariantMass_softRadialTotal {P : Four} (hP : P ∈ futureCone) (s : ℝ) :
    invariantMass (softRadialTotal P s) = Real.exp s * invariantMass P := by
  let m := Real.exp s * invariantMass P
  have hm : 0 < m := mul_pos (Real.exp_pos _) (invariantMass_pos_of_future _ hP)
  have hs := softRadialTotal_future hP s
  apply (sq_eq_sq₀ (invariantMass_pos_of_future _ hs).le hm.le).mp
  rw [invariantMass_sq_of_future _ hs]
  change Real.sqrt (‖P.2‖ ^ 2 + m ^ 2) ^ 2 - ‖P.2‖ ^ 2 = m ^ 2
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), add_sub_cancel_left]

/-- The common radial step takes a timelike shell to the prescribed total,
including when a leg vanishes. -/
theorem softRadialStep_total {n : ℕ} {p : Shell n} (hp : total p ∈ futureCone) (s : ℝ) :
    total (fun i => softRadialStep (total p) s (p i)) = softRadialTotal (total p) s := by
  let P := softRadialTotal (total p) s
  have hShell : (fun i => softRadialStep (total p) s (p i)) =
      shellAt (restShape p) (invariantMass P) P := by
    funext i
    rw [softRadialStep, shellAt, nullVec_restShape p hp, invariantMass_softRadialTotal hp s,
      ← smul_smul, smul_inv_smul₀ (invariantMass_pos_of_future _ hp).ne']
  rw [hShell]
  exact total_shellAt (restShape p) (total_restShape p hp) P (softRadialTotal_future hp s)

theorem softRadialStep_ne_zero {P : Four} (hP : P ∈ futureCone) (s : ℝ)
    {v : Space3} (hv : v ≠ 0) : softRadialStep P s v ≠ 0 := by
  let L := inverseBoost (pairBoost P hP)
  let x := momentumMap L v
  have hx : x ≠ 0 := momentum_ne_zero L hv
  have hRest : rest P (nullVec v) = nullVec x := momentum_null L v
  rw [softRadialStep, hRest, ← nullVec_smul_nonneg (Real.exp_pos s).le]
  exact momentum_ne_zero (pairBoost _ (softRadialTotal_future hP s))
    (smul_ne_zero (Real.exp_pos s).ne' hx)

/-- A single closed neighbourhood of all steps of size at most one stays
compact and timelike. -/
theorem softRadialInterior {U : Set (Shell 2)} (hU : IsCompact U)
    (h : ∀ p ∈ U, total p ∈ futureCone) :
    ∃ δ > (0 : ℝ), ∃ V : Set (Shell 2), IsCompact V ∧
      (∀ q ∈ V, total q ∈ futureCone) ∧
      ∀ p ∈ U, ∀ s : ℝ, |s| ≤ 1 → ∀ q : Shell 2,
        dist q (fun i => softRadialStep (total p) s (p i)) ≤ δ → q ∈ V := by
  let f (z : Shell 2 × ℝ) : Shell 2 := fun i => softRadialStep (total z.1) z.2 (z.1 i)
  let K := f '' (U ×ˢ Icc (-1 : ℝ) 1)
  have hTotal : Continuous (total (n := 2)) := by
    unfold total nullVec
    fun_prop
  have hf : ContinuousOn f (U ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    have hArgs : Continuous (fun z : Shell 2 × ℝ => (total z.1, z.2, z.1 i)) :=
      (hTotal.comp continuous_fst).prodMk
        (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))
    change ContinuousAt (fun x : Shell 2 × ℝ => softRadialStep (total x.1) x.2 (x.1 i)) z
    have hzCone : total z.1 ∈ futureCone := h z.1 hz.1
    exact ContinuousAt.comp' (f := fun x : Shell 2 × ℝ => (total x.1, x.2, x.1 i))
      (x := z) (continuousAt_softRadialStep hzCone z.2 (z.1 i)) hArgs.continuousAt
  have hK : IsCompact K := (hU.prod isCompact_Icc).image_of_continuousOn hf
  have hCone : K ⊆ total ⁻¹' futureCone := by
    rintro _ ⟨⟨p, s⟩, hp, rfl⟩
    change total (fun i => softRadialStep (total p) s (p i)) ∈ futureCone
    rw [softRadialStep_total (h p hp.1)]
    exact softRadialTotal_future (h p hp.1) s
  obtain ⟨δ, hδ, hSub⟩ := hK.exists_cthickening_subset_open
    (isOpen_futureCone.preimage hTotal) hCone
  refine ⟨δ, hδ, Metric.cthickening δ K, hK.cthickening, fun q hq => hSub hq, ?_⟩
  intro p hp s hs q hdist
  exact Metric.mem_cthickening_of_dist_le q (f (p, s)) δ K
    ⟨(p, s), ⟨hp, abs_le.mp hs⟩, rfl⟩ hdist

end QG.Scalar.Scattering
