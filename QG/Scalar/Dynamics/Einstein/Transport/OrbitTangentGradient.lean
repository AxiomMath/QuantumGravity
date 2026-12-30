import QG.Scalar.Geometry.Flow.TangentBounds
import QG.Scalar.Geometry.Flow.TangentStability
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Joint continuity of the linearized gradient on the common signed tangent interval. -/

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- A common small entrance gives tangent intervals and a jointly continuous
linearized gradient for each fixed smooth initial direction. -/
theorem orbit_tangent_gradient {c : Constants} (F : Geometry.EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ K ≥ 1, ∀ {P : Type} [PseudoMetricSpace P] {S : Set P}
      {x : P → Amp} {M : ℕ → ℝ} {δ : ℝ},
      δ ∈ Ioc 0 d →
      (∀ p ∈ S, SmoothEnergy (x p) ∧ xNorm 6 (x p) ≤ δ) →
      (∀ p ∈ S, ∀ m, xNorm m (x p) ≤ M m) →
      ContinuousOn (coordinates 2 ∘ x) S → ∀ {v : Amp}, SmoothEnergy v →
      (∀ p ∈ S, F.TangentInterval K (x p) (F.time / δ)) ∧
      ContinuousOn (fun p : P × ℝ => coordinates 2
        (F.gradient.linearization (F.flow (x p.1) p.2) (F.tangent (x p.1) v p.2)))
        (S ×ˢ Icc (-(F.time / δ)) (F.time / δ)) := by
  obtain ⟨dI, hdI, hdIF, K, hK, hInterval⟩ := F.tangent_intervals
  obtain ⟨dC, hdC, _, hTangent⟩ := F.tangent_continuous
  refine ⟨min dI dC, lt_min hdI hdC, (min_le_left _ _).trans hdIF, K, hK, ?_⟩
  intro P _ S x M δ hδ hx hM hContinuous v hv
  have hδI : δ ∈ Ioc 0 dI := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδC : δ ∈ Ioc 0 dC := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1, hδI.2.trans hdIF⟩
  have hIntervals (p : P) (hp : p ∈ S) : F.TangentInterval K (x p) (F.time / δ) :=
    hInterval hδI (hx p hp).1 (hx p hp).2
  refine ⟨hIntervals, ?_⟩
  let T := F.time / δ
  let J := S ×ˢ Icc (-T) T
  let y (p : P × ℝ) := F.flow (x p.1) p.2
  let w (p : P × ℝ) := F.tangent (x p.1) v p.2
  obtain ⟨B, hB⟩ := F.uniform δ (F.public_size hδF) M
  have hY : ContinuousOn (fun p => coordinates 2 (y p)) J :=
    F.toHamiltonianBranch.family_continuous (r := F.radius) (L := B) le_rfl
      (fun p hp => (hx p hp).1) hContinuous (fun p hp => (hIntervals p hp).solved)
      (fun p hp t ht => hB (x p) (hx p hp).1 (hx p hp).2 (hM p hp) t
        (ht.trans (F.public_time hδ.1).le)) 2
  have hW : ContinuousOn (fun p => coordinates 2 (w p)) J :=
    hTangent (x := x) (w := fun _ => v) (L := fun m => max (M m) (xNorm m v)) hδC
      (fun p hp => ⟨(hx p hp).1, hv, (hx p hp).2⟩)
      (fun p hp m => ⟨(hM p hp m).trans (le_max_left _ _), le_max_right _ _⟩)
      hContinuous continuousOn_const 2
  let G := F.gradient
  let g := physicalRiesz ∘ G.load
  have hBall (p : P × ℝ) (hp : p ∈ J) : inBall G.radius (y p) := by
    have hpBall := ((hIntervals p.1 hp.1).solved.2 p.2 hp.2).1
    exact ⟨hpBall.1, hpBall.2.trans_le F.subset⟩
  have hAnalytic (p : P × ℝ) (hp : p ∈ J) : AnalyticAt ℝ g (coordinates 2 (y p)) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem (hBall p hp)))
  have hEq (p : P × ℝ) (hp : p ∈ J) :
      coordinates 2 (G.linearization (y p) (w p)) =
        fderiv ℝ g (coordinates 2 (y p)) (coordinates 2 (w p)) :=
    G.coordinates_linearization (hBall p hp) (w p)
  intro p hp
  have hDerivative := (hAnalytic p hp).fderiv.continuousAt.comp_continuousWithinAt
    (f := fun q : P × ℝ => coordinates 2 (y q)) (hY p hp)
  exact (hDerivative.clm_apply (hW p hp)).congr hEq (hEq p hp)

end QG.Scalar.Dynamics.Einstein
