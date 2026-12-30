import QG.Scalar.Geometry.Spacetime.CanonicalFiniteDependence

/-! Assemble one common slab for the Hamiltonian evolution and finite dependence. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel QG.Canonical QG.Canonical.CommonDevelopment QG.Scalar.Geometry
open private buffer_mono wait_derivative_mono
  from QG.Scalar.Geometry.Flow.CanonicalEinsteinEvolution

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem evolutionOnSlab {c : Constants} (E : EinsteinFlow c) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ e : Canonical.Evolution (QG.Geometry.einsteinChart c),
      e.flow = E.flow ∧ e.lift = E.base.lift ∧ e.radius = E.radius ∧
      e.small ≤ d₀ ∧ e.small ≤ E.size ∧ e.time ≤ E.time ∧
      ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h) := by
  obtain ⟨dG, hdG, _, hRec, hEq⟩ := E.geometric_evolution
  obtain ⟨dB, hdB, hdBF, τB, hτB, hτBF, hBuffer⟩ := E.tangent_buffer_of_reconstructs_below hdG hRec
  obtain ⟨dD, hdD, _, τD, hτD, _, K, hK, hDeriv⟩ := E.wait_derivative
  let d := min (min d₀ dG) (min dB dD)
  let τ := min τB τD
  have hd : 0 < d := lt_min (lt_min hd₀ hdG) (lt_min hdB hdD)
  have hτ : 0 < τ := lt_min hτB hτD
  have hdB' : d ≤ dB := (min_le_right _ _).trans (min_le_left _ _)
  have hdD' : d ≤ dD := (min_le_right _ _).trans (min_le_right _ _)
  have hdF : d ≤ E.size := hdB'.trans hdBF
  have hdG' : d ≤ dG := (min_le_left _ _).trans (min_le_right _ _)
  have hτF : τ ≤ E.time := (min_le_left _ _).trans hτBF
  have hCap := (mul_le_mul_of_nonneg_left hdF
    (zero_le_one.trans (E.bound_ge_one.trans E.sizes.2.2.1))).trans_lt E.sizes.2.2.2
  let e := E.toHamiltonianBranch.evolution ⟨hd, hτ, E.sizes.2.2.1, hCap⟩
    (buffer_mono E hBuffer hdB' (min_le_left _ _)) (fun y δ hy hs hδ t ht => by
      have htF := ht.trans (div_le_div_of_nonneg_right hτF hδ.1.le)
      exact ⟨((E.dynamics hy hs ⟨hδ.1, hδ.2.trans hdF⟩).2.2 t htF).1,
        hEq y δ hy hs ⟨hδ.1, hδ.2.trans hdG'⟩ t
          (abs_lt.mp (htF.trans_lt (E.public_time hδ.1)))⟩)
  obtain ⟨S, hS, hb⟩ := canonical_linearizes_of_waitDerivative e
    (wait_derivative_mono E hDeriv hdD' (min_le_right _ _)) hK
  exact ⟨e, rfl, rfl, rfl, (min_le_left _ _).trans (min_le_left _ _), hdF, hτF,
    S, hS, EinsteinFlow.goodFamily_tangent_bound hK hb⟩

/-- The same installed background carries the bounds of the supplied
Einstein slab, the two-sided history tangent and finite dependence. -/
theorem backgroundWithFiniteDependence_onSlab {c : Constants} (E : EinsteinFlow c)
    (x : Realized c) (hChart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c) :
    ∃ e : Canonical.Background x, e.flow = E.flow ∧ e.lift = E.base.lift ∧
      e.radius = E.radius ∧ e.small ≤ E.size ∧ e.time ≤ E.time ∧
      (∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
      Canonical.FiniteDependence e := by
  obtain ⟨dI, hdI, _, hInitial⟩ := E.comparisonWait_harmonicInitialPatches
  obtain ⟨dO, hdO, _, hOverlap⟩ := E.comparisonWait_forwardConsistency
  obtain ⟨dB, hdB, _, hBoundary⟩ :=
    E.comparisonWait_boundaryPatches_of_compatible_restart (compatibleRestartAtSection c)
  have hSlab : ∃ e : Canonical.Background x, e.flow = E.flow ∧ e.lift = E.base.lift ∧
      e.radius = E.radius ∧ e.small ≤ min dI (min dO dB) ∧ e.small ≤ E.size ∧ e.time ≤ E.time ∧
      ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h) := by
    unfold Canonical.Background
    rw [hChart]
    exact evolutionOnSlab E (lt_min hdI (lt_min hdO hdB))
  obtain ⟨e, hf, hl, hr, hd, hSize, hTime, hTang⟩ := hSlab
  refine ⟨e, hf, hl, hr, hSize, hTime, hTang, finiteDependence_of_localGeometry e ?_⟩
  intro y δ hy hySize hδ z ε hz hzSize hε t ht s hs _ _
  have hδd := hδ.2.trans hd
  have hεd := hε.2.trans hd
  refine ⟨fun O O' hO hO' σ hm => ?_, fun O O' hO hO' σ _ => ?_, fun O O' _ _ σ _ F hFull => ?_⟩
  · exact hInitial e hf hl hTime hy hz hySize hzSize hδ hε
      (hδd.trans (min_le_left _ _)) (hεd.trans (min_le_left _ _)) ht hs hO hO' σ hm
  · exact hOverlap e hf hl hTime hy hz hySize hzSize hδ hε
      (hδd.trans ((min_le_right _ _).trans (min_le_left _ _))) ht hs hO hO' σ
  · exact hBoundary e hf hl hTime hy hz hySize hzSize hδ hε
      (hδd.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hεd.trans ((min_le_right _ _).trans (min_le_right _ _))) ht hs F hFull

end QG.Scalar.Integration
