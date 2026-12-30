import QG.Scalar.Measurements.Stations.Writing.StationCopyBase
import QG.Scalar.Measurements.Stations.Writing.StationCopyLayout
import QG.Scalar.Measurements.Stations.Writing.StationCopyWeyl
import QG.Scalar.Measurements.Stations.Writing.StationCopyCommute
import QG.Scalar.Measurements.Stations.Writing.StationCopyAmp
import QG.Scalar.Measurements.Stations.Writing.StationCopyFactor

/-! Independent vacuum factors on the same ordinary Fock carrier as the joint drive. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.Enlargement (screenWeyl)
open private screenWeyl_commute from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {c : Constants} {x : Realized c}

/-- An ordinary field with unused vacuum adjoined on the same carrier.
The isometry need not be onto. -/
structure StationCopy (x : Realized c) where
  E : QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen
  K : Hilbert
  J : Split x.H K x.H
  z : K.E
  vacuum : J.pair x.o z = x.o
  weyl : ∀ u, J.left.pull (unitaryOp (screenWeyl x.F u)) = unitaryOp (screenWeyl x.F (E u))

private theorem stationCopy_of_isometry (x : Realized c)
    (E : QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen) : ∃ C : StationCopy x, C.E = E := by
  obtain ⟨K,J,p,hp,h⟩ := stationCopySplit x.F E
  obtain ⟨ho,hw⟩ := stationCopyWeyl x.F E J p hp h
  rw [← show x.o = x.F.o from x.Q.vacuum] at ho
  exact ⟨⟨E,K,J,p 0,ho,hw⟩,rfl⟩

theorem StationCopy.unit (P : StationCopy x) : ‖P.z‖ = 1 := by
  have h := congrArg norm P.vacuum
  rwa [pairNorm, Cutoffs.vacuumNorm x.D, one_mul] at h

theorem StationCopy.residual (P : StationCopy x) {v : QG.Scalar.Laboratory.dialScreen}
    (hv : ∀ u, ⟪v, P.E u⟫_ℂ = 0) (A : Op x.H) :
    Commute (unitaryOp (screenWeyl x.F v)) (P.J.left.pull A) := by
  apply stationCopyCommute x.F P.J
  intro u
  rw [P.weyl]
  exact screenWeyl_commute _ (by rw [hv]; rfl)

variable {ι : Type} {V : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (V i)]

/-- The joint field and separate fields agree on their assigned bands.
Off the bands a separate field still uses its whole original screen. -/
structure StationCopies (x : Realized c) (V : ι → Submodule ℂ RealFrameAmbient)
    [∀ i, CompleteSpace (V i)] where
  common : StationCopy x
  own : ι → StationCopy x
  orthogonal : ∀ i j, i ≠ j → ∀ u v, ⟪(own i).E u, (own j).E v⟫_ℂ = 0
  distance : ∀ i (u : QG.Scalar.Laboratory.dialScreen), ‖(own i).E u - common.E u‖ ≤
    2*‖(u : RealFrameAmbient) - (V i).starProjection (u : RealFrameAmbient)‖

theorem stationCopies [Fintype ι] (x : Realized c) (b : WhiteBasis)
    (hv : ∀ i, V i ≤ Geometry.amplitudeSpace) (ho : Pairwise fun i j => V i ⟂ V j) :
    Nonempty (StationCopies x V) := by
  obtain ⟨E,hE⟩ := stationCopyBase b (Option ι)
  obtain ⟨B,hB,_,h⟩ := stationCopyLayout E hE V hv ho
  obtain ⟨P,hP⟩ := stationCopy_of_isometry x (E none)
  choose Q hQ using fun i => stationCopy_of_isometry x (B i)
  refine ⟨⟨P,Q,fun i j hij u v => ?_,fun i u => ?_⟩⟩
  · rw [hQ,hQ]
    exact hB _ _ hij _ _
  · rw [hQ,hP]
    exact h i u

namespace StationCopies

variable (C : StationCopies x V)

theorem commute (i j : ι) (hij : i ≠ j) (A B : Op x.H) :
    Commute ((C.own i).J.left.pull A) ((C.own j).J.left.pull B) := by
  apply stationCopyCommute x.F (C.own j).J
  intro v
  rw [(C.own j).weyl]
  apply Commute.symm
  exact (C.own i).residual (fun u => C.orthogonal j i hij.symm v u) A

/-- Full vacuum expectations, including non-self-adjoint effects and
arbitrary order of distinct factors. -/
theorem factor (A : ι → Op x.H) (l : List ι) (hl : l.Nodup) :
    ev x.o (l.map (fun i => (C.own i).J.left.pull (A i))).prod =
      (l.map (fun i => ev x.o (A i))).prod :=
  stationCopyFactor (fun i => (C.own i).J) x.o (Cutoffs.vacuumNorm x.D)
    (fun i => (C.own i).z) (fun i => (C.own i).vacuum) C.commute A l hl

theorem change (i : ι) {f : Amp} (hf : Amplitude f) :
    normAmp (stationCopyAmp (C.own i).E f - stationCopyAmp C.common.E f) ≤
      2*‖ampLp f - (V i).starProjection (ampLp f)‖ := by
  obtain ⟨ha,ha',_⟩ := stationCopyAmp_valid (C.own i).E hf
  obtain ⟨hb,hb',_⟩ := stationCopyAmp_valid C.common.E hf
  rw [← ampLp_norm (amplitude_sub ha hb),ampLp_sub ha hb,ha',hb']
  exact C.distance i (Geometry.amplitudePoint hf)

end StationCopies

end QG.Scalar.Measurements.Stations
