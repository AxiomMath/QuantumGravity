import QG.Scalar.Measurements.Stations.Optics.StationLaunchSum
import QG.Scalar.Measurements.Stations.Optics.StationLaunchExtendAlgebra

/-! Extend the selected compact writer launches to every raw port. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.Null QG.Canonical.Stations
open QG.Canonical.StationPlacement
open QG.ScalarModel.Null (Harmonics)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {N : ℕ} {k : Scale N} {b L σ : ℝ} {H : Harmonics} {χ : Test}
  {P : Prior e χ b H} {S : History → Tangent}

/-- Separate switch-date intervals supply the required source-locus disjointness. -/
theorem stationLaunch_disjoint_of_dates {ι : Type*} {J : ι → Source} {I : ι → Set ℝ}
    (hDates : ∀ i, Prod.fst '' locus (J i) ⊆ I i)
    (hApart : Pairwise fun i j => Disjoint (I i) (I j)) :
    Pairwise fun i j => Disjoint (locus (J i)) (locus (J j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  exact Set.disjoint_left.mp (hApart hij) (hDates i ⟨p,hi,rfl⟩) (hDates j ⟨p,hj,rfl⟩)

/-- The regular signed physical Ward ray supplies precisely the continuity
used to integrate the original initial-dual pairing. -/
theorem stationLaunch_ward_continuous {z : Label} (D : Diamond e b z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {τ δ : ℝ} (hSlab : D.slab = Ioo (-τ) τ) (hδ : δ ∈ Ioc 0 e.small)
    (htime : τ ≤ e.time/δ) (hsize : xNorm 6 (energyData c z) < δ) (v : Label) :
    ContinuousOn (launchWardDirection D v).1 (Prod.fst ⁻¹' D.slab) ∧
      ContinuousOn (launchWardDirection D v).2 (Prod.fst ⁻¹' D.slab) := by
  have h := (wardVariation_homogeneous D B hLift hRadius hSlab hδ htime hsize v).1 1
  exact ⟨h.1.continuousOn,h.2.continuousOn⟩

/-- Extend by zero in the full matrix coordinates and apply the inverse radial
mixing to the selected compact sources on each fixed angular fibre and slot. -/
theorem stationLaunch_extend (A : Slots P k) (θ : P.box) (hL : 0 < L)
    (hWard : ∀ v : Label,
      ContinuousOn (launchWardDirection (P.D θ.val) v).1 (Prod.fst ⁻¹' (P.D θ.val).slab) ∧
      ContinuousOn (launchWardDirection (P.D θ.val) v).2 (Prod.fst ⁻¹' (P.D θ.val).slab))
    (U : k.Ports → Bool → CompactAxis (P.D θ.val) S L (2*σ) σ)
    (J : k.Ports → Bool → Source)
    (hWitness : ∀ i s, StationLaunchWitness (U i s) (J i s))
    (hClear : ∀ i s, StationLaunchClearance (U i s))
    (hDis : ∀ (col : Fin k.cols) (band : Fin k.s) (disk : Fin 5) (s : Bool),
      Pairwise fun (r r' : Fin k.rows) =>
        Disjoint (locus (J ((r,col),band,disk) s)) (locus (J ((r',col),band,disk) s))) :
    ∃ sources : A.layout.Ports → Bool → CompactAxis (P.D θ.val) S L (2*σ) σ,
      (∀ j s, ∃ ε > (0 : ℝ), ∀ u ∈ Icc (2*σ-σ) (2*σ+σ),
        u ∈ (P.D θ.val).slab ∧ ∀ y ∈ (sources j s).footprint u,
          Metric.ball (u,y) ε ⊆ (P.D θ.val).domain) ∧
      (∀ i s, A.layout.selected (fun j => (sources j s).axis) i = (U i s).axis) ∧
      (∀ j s, (sources j s).axis =
        ∑ r, A.layout.mixing j.2.1 j.2.2 j.1.1 (A.layout.select r) • (U ((r,j.1.2),j.2) s).axis) ∧
      (∀ j s, (sources j s).footprint = fun u => ⋃ r : Fin k.rows, (U ((r,j.1.2),j.2) s).footprint u) ∧
      (∀ j s, StationLaunchWitness (sources j s)
        (∑ r, A.layout.mixing j.2.1 j.2.2 j.1.1 (A.layout.select r) • J ((r,j.1.2),j.2) s)) := by
  classical
  let : Nonempty (Fin k.rows) := ⟨⟨0,k.usable.2.2.1⟩⟩
  let coeff (j : A.layout.Ports) (r : Fin k.rows) := A.layout.mixing j.2.1 j.2.2 j.1.1 (A.layout.select r)
  have hOut (j : A.layout.Ports) (s : Bool) := stationLaunch_compact_sum hL hWard
    (fun r : Fin k.rows => U ((r,j.1.2),j.2) s)
    (fun r : Fin k.rows => J ((r,j.1.2),j.2) s) (coeff j)
    (fun r => hWitness ((r,j.1.2),j.2) s) (hDis j.1.2 j.2.1 j.2.2 s)
    (fun r => hClear ((r,j.1.2),j.2) s)
  choose sources hAxis hFoot hSites hRawWitness using hOut
  refine ⟨sources,hSites,?_,hAxis,hFoot,hRawWitness⟩
  intro i s
  simp_rw [hAxis]
  exact stationLaunch_inverse_selected A.layout (fun j => (U j s).axis) i

end QG.Scalar.Measurements.Stations
