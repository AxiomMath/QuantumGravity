import QG.Scalar.Measurements.Stations.Ward.StationWardAdvanced
import QG.Scalar.Measurements.Stations.Ward.StationModePairs
import QG.Scalar.Measurements.Stations.Ward.StationWardDriven
import QG.Scalar.Measurements.Stations.Ward.StationWardForceEnergy

/-! Assemble the scalar and high-pair components and sum their drive costs. -/

noncomputable section

open Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

open private stationPolarMode stationPolarMode_notOrdinary stationPolarMode_injective
  stationPolarMode_exists from QG.Scalar.Measurements.Stations.Ward.StationModePairs

namespace StationWardAdvanced
variable {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H}
  {h : ℝ} {f : ModeIndex → QuotientPoint → ℝ} (Y : StationWardAdvanced C h f)

def component (j : ModeIndex) : QuotientPoint → ℝ :=
  Function.extend stationPolarMode (fun q p => Y.polar q.1 p q.2) Y.scalar j

theorem component_scalar (j : ModeIndex) (hj : j.type = .odd ∨ j.degree < 2) :
    Y.component j = Y.scalar j := by
  apply Function.extend_apply'
  rintro ⟨⟨m,i⟩, rfl⟩
  exact stationPolarMode_notOrdinary m i hj

theorem component_pair (m : StationPolarIndex) (i : Fin 2) :
    Y.component (seedMasterHighPair m.1.property m.2 i) = fun q => Y.polar m q i := by
  exact stationPolarMode_injective.extend_apply (fun q p => Y.polar q.1 p q.2) Y.scalar (m,i)

theorem driven (j : ModeIndex) : StationWardDriven b h (Y.component j) := by
  by_cases hj : j.type = .odd ∨ j.degree < 2
  · rw [Y.component_scalar j hj]
    obtain ⟨hw, ha, hz⟩ := Y.ordinary j hj
    exact ⟨fun q ht hb hr => (hw q ht hb hr).1, ha, hz⟩
  · obtain ⟨hType, hDegree⟩ := not_or.mp hj
    let m : StationPolarIndex := ⟨⟨j.degree, Nat.le_of_not_gt hDegree⟩, j.component⟩
    obtain ⟨i, hi⟩ := stationPolarMode_exists j hType m.1.property
    have hIndex : seedMasterHighPair m.1.property m.2 i = j := hi
    rw [← hIndex, Y.component_pair m i]
    obtain ⟨hw, ha, hz⟩ := Y.coupled m
    refine ⟨fun q ht hb hr => contDiffAt_pi.mp (hw q ht hb hr).1 i, ?_, ?_⟩
    · intro t ht
      exact ⟨contDiffAt_pi.mp (ha t ht).1 i, congrFun (ha t ht).2 i⟩
    · intro q ht hb hr
      exact congrFun (hz q ht hb hr) i

theorem drive_sum (J S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    (split : ∀ F : ModeIndex → ℝ, Function.support F ⊆ ↑J →
      ∑ j ∈ J, F j = (∑ j ∈ S, F j) +
        ∑ m ∈ P, ∑ i, F (seedMasterHighPair m.1.property m.2 i))
    (off : ∀ j ∉ J, f j = 0) {L : ℝ}
    (hs : ∀ j ∈ S, stationWardDriveCost b (Y.scalar j) ≤ L * stationWardForceCost b (f j))
    (hp : ∀ m ∈ P, (∑ i, stationWardDriveCost b (fun q => Y.polar m q i)) ≤
      L * ∑ i, stationWardForceCost b (f (seedMasterHighPair m.1.property m.2 i))) :
    (∑ j ∈ J, stationWardDriveCost b (Y.component j)) ≤ L * ∑ j ∈ J, stationWardForceCost b (f j) := by
  classical
  let drive (j : ModeIndex) := stationWardDriveCost b (Y.component j)
  let cost (j : ModeIndex) := if j ∈ J then drive j else 0
  let force (j : ModeIndex) := stationWardForceCost b (f j)
  have hCostSupp : Function.support cost ⊆ ↑J :=
    Function.support_subset_iff'.mpr fun j hj => ite_eq_right hj
  have hForceSupp : Function.support force ⊆ ↑J := by
    apply Function.support_subset_iff'.mpr
    intro j hj
    simp [force, off j hj, stationWardForceCost]
  have hNonneg (j : ModeIndex) : 0 ≤ drive j := by
    unfold drive stationWardDriveCost
    exact intervalIntegral.integral_nonneg C.P.radius_pos.le fun _ _ =>
      intervalIntegral.integral_nonneg C.P.radius_pos.le fun _ _ =>
        add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCost (j : ModeIndex) : cost j ≤ drive j := by
    by_cases hj : j ∈ J
    · simp only [cost, ite_eq_left hj, le_refl]
    · simpa only [cost, ite_eq_right hj] using hNonneg j
  have hScalar (j : ModeIndex) (hj : j ∈ S) : cost j ≤ L * force j :=
    (hCost j).trans (by simpa only [drive, force, Y.component_scalar j (ho j hj)] using hs j hj)
  have hPolar (m : StationPolarIndex) (hm : m ∈ P) :
      (∑ i, cost (seedMasterHighPair m.1.property m.2 i)) ≤
        L * ∑ i, force (seedMasterHighPair m.1.property m.2 i) := by
    exact (Finset.sum_le_sum fun i _ =>
      hCost (seedMasterHighPair m.1.property m.2 i)).trans
        (by simpa only [drive, force, Y.component_pair] using hp m hm)
  calc
    _ = ∑ j ∈ J, cost j := Finset.sum_congr rfl fun j hj => by simp only [cost, ite_eq_left hj, drive]
    _ = (∑ j ∈ S, cost j) + ∑ m ∈ P, ∑ i, cost (seedMasterHighPair m.1.property m.2 i) :=
      split cost hCostSupp
    _ ≤ (∑ j ∈ S, L * force j) + ∑ m ∈ P, L * ∑ i, force (seedMasterHighPair m.1.property m.2 i) :=
      add_le_add (Finset.sum_le_sum hScalar) (Finset.sum_le_sum hPolar)
    _ = L * ((∑ j ∈ S, force j) + ∑ m ∈ P, ∑ i, force (seedMasterHighPair m.1.property m.2 i)) := by
      simp only [mul_add, Finset.mul_sum]
    _ = _ := congrArg (L * ·) (split force hForceSupp).symm

end StationWardAdvanced

end QG.Scalar.Measurements.Stations
