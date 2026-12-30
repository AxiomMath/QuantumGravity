import QG.Scalar.Scattering.LateTime.Angles.LatePoleOrder
import QG.Scalar.Scattering.LateTime.Angles.LateAngularOffset

/-! On a rotating pair chart, the nearest order is fixed along each
moving path. Its physical displacement and first differences have
the same small rest-frame factor. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding Canonical LogMass ActiveBands

variable {K : KernelRS 2 2} {R : Shell 2 → VacancyRotation}
    {u v z : Shell 2} {δ J G ρ : ℝ} {b : Bool}

private theorem late_pole_along (hu : total u = (1,0)) (hz : total z ∈ futureCone)
    (hR : (R z).val ∘ v = restShape z) :
    latePoleSide (restShape (latePairShell R u z)) (restShape z) = latePoleSide u v := by
  have hp : restShape (latePairShell R u z) = (R z).val ∘ u :=
    restShape_shellAt _ (late_pair_total (R z) hu) _ hz
  rw [hp,← hR,late_pole_rotate]

theorem late_pole_track (b : Bool) (hu : total u = (1,0)) (hG : 0 ≤ G)
    (hr : ∀ᶠ y in 𝓝 z, total y ∈ futureCone ∧ (R y).val ∘ v = restShape y)
    (ht : LateLabTrack (m:=0) (l:=0) K δ J G (latePairShell R u) z) :
    LateLabTrack (m:=0) (l:=0) (latePoleKernel b K) δ J G (latePairShell R u) z := by
  refine ⟨ht.1,ht.2.1,?_⟩
  intro hl i j
  by_cases h : latePoleSide u v = b
  · refine (ht.2.2 hl i j).congr ?_
    filter_upwards [hr] with y hy
    exact ite_eq_left ((late_pole_along hu hy.1 hy.2).trans h)
  refine LateLabJet.zero ?_ hG
  filter_upwards [hr] with y hy
  exact ite_eq_right (fun he => h ((late_pole_along hu hy.1 hy.2).symm.trans he))

set_option maxHeartbeats 600000 in
theorem late_pole_chord (hu : total u = (1,0)) (hv : total v = (1,0))
    (hr : ∀ᶠ y in 𝓝 z, total y ∈ futureCone ∧ (R y).val ∘ v = restShape y)
    (he : (total z).1 ≤ 1) (hJ : 1 ≤ J)
    (hm : ∀ w : Shell 2, total w = (1,0) → LateMotion (latePairShell R w) z J)
    (hρ : 0 ≤ ρ)
    (hgap : ∀ (p q : Shell 2) (i j : Spins 2), K p q i j ≠ 0 → pairDistance p q i j ≤ ρ^2)
    {i j : Spins 2} (hn : latePoleKernel b K (latePairShell R u z) z i j ≠ 0) :
    let F := fun y : Shell 2 => latePairShell R u y - y ∘ latePoleOrder b
    ‖F z‖ ≤ 2*ρ ∧ ∀ᶠ y in 𝓝 z, ‖F z - F y‖ ≤ 4*J*ρ*‖z-y‖ := by
  intro F
  obtain ⟨hz,hv'⟩ := hr.self_of_nhds
  let p := latePairShell R u z
  let σ := latePoleOrder b
  have ht : total p = total z := total_shellAt _ (late_pair_total (R z) hu) _ hz
  have hp : restShape p = (R z).val ∘ u := restShape_shellAt _ (late_pair_total _ hu) _ hz
  have hside : latePoleSide (restShape p) (restShape z) = b := by
    by_contra h
    exact hn (ite_eq_right h)
  have hK : K p z i j ≠ 0 := by
    intro h
    exact hn ((ite_eq_left hside).trans h)
  have hd : ‖u - v ∘ σ‖ ≤ ρ := by
    have h := (late_pole_distance (ht.symm ▸ hz : total p ∈ futureCone) ht i j).trans
      (hgap p z i j hK)
    rw [hside,hp,← hv'] at h
    change ‖(R z).val ∘ u - (R z).val ∘ (v ∘ σ)‖^2 ≤ ρ^2 at h
    rw [late_pole_rotate_sub] at h
    exact (sq_le_sq₀ (norm_nonneg _) hρ).mp h
  have heq : ∀ᶠ y in 𝓝 z, F y = latePairShell R u y - latePairShell R (v ∘ σ) y := by
    filter_upwards [hr] with y hy
    have hy' : latePairShell R v y = y := by
      change shellAt ((R y).val ∘ v) (invariantMass (total y)) (total y) = _
      rw [hy.2,shellAt_restShape _ hy.1]
    exact congrArg (latePairShell R u y - ·) (congrArg (fun w : Shell 2 => w ∘ σ) hy'.symm)
  obtain ⟨h₁,h₂⟩ := late_angular_offset hz he hJ hm hu ((total_perm σ v).trans hv) hd
  rw [heq.self_of_nhds]
  refine ⟨h₁,?_⟩
  filter_upwards [heq,h₂] with y hy hs
  rwa [hy]

end QG.Scalar.Scattering
