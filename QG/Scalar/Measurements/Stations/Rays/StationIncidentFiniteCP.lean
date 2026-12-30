import QG.Scalar.Measurements.Stations.Recovery.StationAccessDuality
import QG.Scalar.Measurements.Stations.Readout.StationFaceCompression
import QG.Scalar.Measurements.Stations.Recovery.StationFiniteSwap
import QG.Scalar.Measurements.Stations.Rays.StationIncidentScreen
import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneAccess
import QG.Scalar.Measurements.Stations.QuantumFields.StationScreenPlanes

/-! Ordinary CCR duality and the finite normal approximation at the two faces. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Laboratory.Enlargement QG.Scalar.Records

namespace QG.Scalar.Measurements.Stations

open private stationFockUnit from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeVacuum

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The exterior commutant is covered by the generated interior and
has the finite normal approximation there. Central directions and
both complex summands of the screen are allowed. -/
theorem stationScreenFiniteCP {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (K : ClosedSubmodule ℝ dialScreen) (M N : Algebra H)
    (hIn : ∀ u ∈ K, unitaryOp (screenWeyl F u) ∈ generated M)
    (hOut : ∀ u ∈ K.symplComp, unitaryOp (screenWeyl F u) ∈ N) :
    commutant N ⊆ generated M ∧ ∀ (n : ℕ) (I : Iso (Dits n) H) (ε : ℝ), 0 < ε →
      StationFiniteCP I (generated M) (commutant N) ε := by
  obtain ⟨D,hD,hDense,hPlanes⟩ := stationScreenPlanes areaEnclosureScreenHilbert K
  have h (T : Op H) (hT : T ∈ commutant N) (u : dialScreen) (hu : u ∈ K.symplComp) :
      Commute T (unitaryOp (screenWeyl F u)) := hT _ (hOut _ hu)
  refine ⟨stationAccessDuality M N fun u _ hδ =>
    stationPlaneEntries F K D hD hDense hPlanes M (commutant N) hIn h u hδ,?_⟩
  intro n I ε hε
  let _ : Nontrivial H.E := nontrivial_of_ne F.o 0 (by
    have ho := stationFockUnit F
    intro he
    simp [he] at ho)
  obtain ⟨A,hA,hApprox⟩ := stationPlaneEntries F K D hD hDense hPlanes M (commutant N) hIn h
    (fun i => I (ket i)) (half_pos hε)
  exact stationFiniteCP_of_access I _ _ A hA hε hApprox

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}

/-- On the literal completed incident labels, the normal finite factorization
is uniform over the unit ball of the entire exterior commutant. -/
theorem stationIncidentFiniteCP (V : Inverse H D positive C)
    (A : Set Profile) (hA : realClosed D.B A) :
    let M := generated (unitaryOp '' (x.F.D '' (V.f '' A)))
    let N := commutant (unitaryOp '' (x.F.D '' stationExterior (V.f '' A)))
    M = N ∧ ∀ (n : ℕ) (I : Iso (Dits n) x.H) (ε : ℝ), 0 < ε →
      StationFiniteCP I M N ε := by
  obtain ⟨K,hIn,hOut⟩ := stationIncidentScreen V A hA
  obtain ⟨hLe,hFinite⟩ := stationScreenFiniteCP x.F K _ _ hIn hOut
  refine ⟨Set.Subset.antisymm (stationOrdinaryAccess_commute x.F _ ?_) hLe, hFinite⟩
  rintro _ ⟨p,hp,rfl⟩
  exact (V.norm p (hA.1 _ hp)).1

/-- Both compression orders on both physical algebras from the uniform
marked flight at the same background. -/
theorem stationFaceCompression_of_flight (w : Field x) (V : Inverse H D positive C)
    (S : History → Tangent) (A : Set Profile) (hA : realClosed D.B A)
    (B : Shear c) (T : Sectors x.H) (white : WhiteBasis)
    (hx : x.θ.boundary = B.boundary T white)
    (K : Set ℝ) (hRet : StationFlightLimit w S z K) :
    FaceCompressionComparison w V S A K :=
  stationFaceCompression w V S A hA B T white hx (stationIncidentFiniteCP V A hA).2 K hRet

end QG.Scalar.Measurements.Stations
