import QG.Scalar.Scattering.Clustering.FastShiftSpectator
import QG.Canonical.ActiveBands

/-! Vanishing of the active conversion across disjoint Cartesian spectator supports. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical LogMass
open private fastShift_spectator_ae_zero fastShift_transform_ae_zero
  from QG.Scalar.Scattering.Clustering.FastShiftSpectator

variable {c : Constants} {x : Realized c}

private theorem fastConversion_free_support (t : ℝ) {u : x.H.E}
    {P : Shell 3 → Spins 3 → Prop}
    (h : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 u k i ≠ 0 → P k i) :
    ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 (x.F.free t u) k i ≠ 0 → P k i := by
  filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) 3 u, h] with k hFree hSupport
  intro i hi
  apply hSupport i
  intro hZero
  apply hi
  change x.F.wave 3 (x.F.free t u) k = _ at hFree
  rw [hFree, Pi.smul_apply, hZero, smul_zero]

/-- A tensor spectator inside the Cartesian region P is absent from the
first column. All remaining spectators are absent from the second column.
The free evolution preserves both restrictions at every date. -/
theorem fastConversion_spectator_miss (p : Packets x) (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (K : KernelRS 2 2) (P : Set Space3) {u v : x.H.E}
    (hu : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 u k i ≠ 0 → ∀ j, i j ≠ sc → k j ∉ P)
    (hv : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 v k i ≠ 0 → ∀ j, i j ≠ sc ∧ k j ∈ P)
    (t : ℝ) :
    RadialForms.lifted x (RadialForms.active p ϑ w K) 1 (x.F.free t u) (x.F.free t v) = 0 := by
  classical
  let U := x.F.free t u
  let V := x.F.free t v
  let offRegion (k : Shell 1) (a : Spins 1) := a 0 ≠ sc → k 0 ∉ P
  let inRegion (k : Shell 1) (a : Spins 1) := a 0 ≠ sc ∧ k 0 ∈ P
  have hU (a : Spins 1) := fastShift_spectator_ae_zero U a offRegion
    ((fastConversion_free_support t hu).mono fun _ hk i hi => hk i hi (Fin.natAdd 2 (0 : Fin 1)))
  have hV (a : Spins 1) := fastShift_spectator_ae_zero V a inRegion
    ((fastConversion_free_support t hv).mono fun _ hk i hi => hk i hi (Fin.natAdd 2 (0 : Fin 1)))
  have hCoarea := p.coarea 2 2 (by decide) (by decide)
  obtain ⟨hLeft, hRight⟩ := ae_shell_projections hCoarea (local_marginals hCoarea)
  have hEntry {f g : Sector 2} (h : f =ᵐ[volume] 0 ∨ g =ᵐ[volume] 0) :
      RadialForms.entry p K f g = 0 := by
    apply integral_eq_zero_of_ae
    rcases h with hf | hg
    · filter_upwards [hLeft.ae hf] with z hz
      simp [contraction, hz]
    · filter_upwards [hRight.ae hg] with z hz
      simp [contraction, hz]
  change RadialForms.lifted x (RadialForms.active p ϑ w K) 1 U V = 0
  unfold RadialForms.lifted
  refine mul_eq_zero.mpr (.inr ?_)
  apply Finset.sum_eq_zero
  intro a _
  apply integral_eq_zero_of_ae
  filter_upwards [hU a, hV a, spectator_cartesian_ordered 2 1 U a,
    spectator_cartesian_ordered 2 1 V a] with k hUk hVk hUOrd hVOrd
  unfold RadialForms.active
  by_cases h : inRegion k a
  · have hZero := hUk (fun hOff => hOff h.1 h.2)
    have hTransform := fastShift_transform_ae_zero ϑ hw hUOrd hZero
    rw [hEntry (.inl hZero), hEntry (.inl hTransform), sub_self, zero_div, Pi.zero_apply]
  · have hZero := hVk h
    have hTransform := fastShift_transform_ae_zero ϑ hw hVOrd hZero
    rw [hEntry (.inr hTransform), hEntry (.inr hZero), sub_self, zero_div, Pi.zero_apply]

/-- The physical odd conversion bands have zero sum on the separated
spectator supports. -/
theorem fastConversion_spectator_miss_odd (p : Packets x) (ϑ : Cutoff) (d : ActiveBands.Data)
    (A : CollisionData) (P : Set Space3) {u v : x.H.E}
    (hu : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 u k i ≠ 0 → ∀ j, i j ≠ sc → k j ∉ P)
    (hv : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 v k i ≠ 0 → ∀ j, i j ≠ sc ∧ k j ∈ P)
    (t : ℝ) :
    HasSum (fun k : ℕ => RadialForms.lifted x
      (RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1)))
        (ActiveBands.block d A c (2*k+1) 2 2)) 1 (x.F.free t u) (x.F.free t v)) 0 := by
  refine hasSum_zero.congr_fun fun k => ?_
  exact fastConversion_spectator_miss p ϑ (w := some (ActiveBands.width d (2*k+1)))
    (ActiveBands.width_bounds d (2*k+1))
    (ActiveBands.block d A c (2*k+1) 2 2) P hu hv t

end QG.Scalar.Scattering
