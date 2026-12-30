import QG.Scalar.Scattering.Reserves.CellProfile
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The exact tensor-range condition retains count and lab-energy support. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private theorem reserve_transport_support (p : Profile c M ϑ j) (s : ShapeField n) (k : Shell n) :
    transportedProfile p s k ≠ 0 →
      (total k).1 / c.mass ∈ M.cell j ∧ eligible c M j (total k).2 := by
  intro h
  have hm : massShell k := by
    by_cases hm : massShell k
    · exact hm
    · exact False.elim (h (by funext i; simp only [transportedProfile, ite_eq_right hm, Pi.zero_apply]))
  have hval : p.value (total k).2 (logCoordinate ϑ (total k)) ≠ 0 := by
    intro he
    exact h (by funext i; simp [transportedProfile, hm, he])
  have hel : eligible c M j (total k).2 := by
    by_contra hn
    exact hval (congrFun (p.absent _ hn) _)
  have hY := (p.interior _ hel).2 ((p.supported _ hel)
    (subset_tsupport _ hval))
  have hP : ‖(total k).2‖ < (total k).1 := future_total_of_massShell hm
  change M.edge j < physicalEnergy c ϑ (total k).2 (logCoordinate ϑ (total k)) ∧
    physicalEnergy c ϑ (total k).2 (logCoordinate ϑ (total k)) < M.edge (j+1) at hY
  rw [physicalEnergy, momentumAt_logCoordinate ϑ _ hP] at hY
  exact ⟨⟨hY.1.le, hY.2⟩, hel⟩

theorem reserveTensorRange_spatial_support (x : Realized c) (p : Profile c M ϑ j)
    {shapes : Space3 → Set (Shell n)} {v : x.H.E} (hv : tensorRange x p shapes v) :
    ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
      energy c k ∈ M.cell j ∧ eligible c M j (freeTotal c.hbar k).2 := by
  obtain ⟨_, s, _, hs⟩ := hv
  filter_upwards [hs] with k hk h
  have h' : transportedProfile p s (c.hbar • k) ≠ 0 := by
    intro hz
    exact h (by rw [hk]; funext i; simp [cartesian, hz])
  rw [energy, freeTotal_eq_total]
  exact reserve_transport_support p s _ h'

theorem reserveTensorRange_cell (x : Realized c) (p : Profile c M ϑ j)
    {shapes : Space3 → Set (Shell n)} {v : x.H.E} (hv : tensorRange x p shapes v) :
    cellProjection x M j v = v := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply S.ext
  intro l
  let A := (fun e : ℝ => e / c.mass) ⁻¹' M.cell j
  have hA : MeasurableSet A := (continuous_id.div_const c.mass).measurable measurableSet_Ico
  have hw := x.F.particles (Prod.fst ⁻¹' A) (measurable_fst hA) l v
  rw [← x.F.totalEnergy A hA] at hw
  change x.F.wave l (cellProjection x M j v) =ᵐ[volume] x.F.wave l v
  by_cases hl : l = n
  · subst l
    filter_upwards [hw, reserveTensorRange_spatial_support x p hv] with k hk hs
    rw [show x.F.wave n (cellProjection x M j v) k = _ from hk]
    by_cases h0 : x.F.wave n v k = 0
    · rw [h0, ite_self]
    · exact ite_eq_left (hs h0).1
  · filter_upwards [hw,hv.1 l hl] with k hk h0
    rw [show x.F.wave l (cellProjection x M j v) k = _ from hk, h0]
    change (if _ then (0 : Spins l → ℂ) else 0) = 0
    exact ite_self _

end QG.Scalar.Scattering
