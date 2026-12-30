import QG.Scalar.Dynamics.Radiation.Shares.BroadSquarePrice
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSpectralParts

/-! Assemble local square prices on the original physical energy resolution. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The local square prices assemble with the same constant, and the
unmasked output stays within the enlarged physical energy band. -/
theorem broad_square_band {c : Constants} {a b r R ε : ℝ} (hr : r ≤ R) (hε : 0 ≤ ε)
    (J : ℕ → Set ℝ) (hJ : ∀ j, MeasurableSet (J j))
    (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (U V : Unitary completedHilbert completedHilbert)
    (hParts : ∀ j v, let E := (base c).F.energy; let w := E.P (J j) v
      E.P (J j) (U w) = U w ∧ E.P (J j) (V w) = V w)
    (hOff : ∀ v, let w := (base c).F.energy.P (⋃ j, J j)ᶜ v; U w = w ∧ V w = w)
    (hLocal : ∀ j d, d ∈ J j → d ∈ Icc a b → J j ⊆ Icc (d/2) (2*d) ∧
      ∀ v : completedHilbert.E, ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P
        (Iic r) v = v → (base c).F.energy.P (J j) v = v → BroadSquarePrice c R ε U V v) :
    BroadSquareBand c a b r R ε U V := by
  intro v hv hs
  let E : Spectrum completedHilbert := (base c).F.energy
  let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
  let Q := Sq.P (Iic R)
  let P := E.P (Icc (a/2) (2*b))
  let D := (⋃ j, J j)ᶜ
  let wOff := E.P D v
  have hD : MeasurableSet D := (MeasurableSet.iUnion hJ).compl
  have hSqPiece {s : ℝ} {A : Set ℝ} (hA : MeasurableSet A) (hFixed : Sq.P (Iic s) v = v) :
      Sq.P (Iic s) (E.P A v) = E.P A v :=
    (DFunLike.congr_fun (broad_square_energy_commute (c := c) hA s).eq v).trans
      (congrArg (E.P A) hFixed)
  have hBandPiece (j : ℕ) : let w := E.P (J j) v
      P (U w) = U w ∧ BroadSquarePrice c R ε U V w := by
    intro w
    by_cases hw : w = 0
    · simp [hw, BroadSquarePrice]
    have hRead : E.P (J j ∩ Icc a b) v = w := by
      rw [E.inter _ _ (hJ j) measurableSet_Icc]
      change E.P (J j) (E.P (Icc a b) v) = w
      rw [hv]
    have hHit : (J j ∩ Icc a b).Nonempty := by
      by_contra hEmpty
      apply hw
      rw [← hRead, Set.not_nonempty_iff_eq_empty.mp hEmpty]
      exact (lawZero E MeasurableSet.empty _).mp measure_empty
    obtain ⟨d, hd, hdb⟩ := hHit
    obtain ⟨hRatio, hPrice⟩ := hLocal j d hd hdb
    have hEnlarged : J j ⊆ Icc (a/2) (2*b) := hRatio.trans
      (Icc_subset_Icc (by linarith [hdb.1]) (by linarith [hdb.2]))
    have hFixed := (hParts j v).1
    refine ⟨?_, hPrice w (hSqPiece (hJ j) hs)
      (outer_projection_of_subset E (hJ j) (hJ j) Subset.rfl v)⟩
    calc
      P (U w) = P (E.P (J j) (U w)) := congrArg P hFixed.symm
      _ = E.P (J j) (U w) := outer_projection_of_subset E (hJ j) measurableSet_Icc hEnlarged (U w)
      _ = U w := hFixed
  have hUOff : U wOff = wOff := (hOff v).1
  have hVOff : V wOff = wOff := (hOff v).2
  let F : Op completedHilbert := unitaryOp U - unitaryOp V
  have hF (j : ℕ) : let w := E.P (J j) v
      E.P (J j) (F w) = F w ∧ ‖F w‖ ≤ ε*‖w‖ := by
    intro w
    refine ⟨?_, (hBandPiece j).2.1⟩
    change E.P (J j) (U w - V w) = U w - V w
    have hU : E.P (J j) (U w) = U w := (hParts j v).1
    have hV : E.P (J j) (V w) = V w := (hParts j v).2
    rw [map_sub, hU, hV]
  have hFOff : F wOff = 0 := by
    change U wOff - V wOff = 0
    rw [hUOff, hVOff, sub_self]
  have hPair := broad_spectral_parts E J hJ hApart F v hε hF hFOff
  let G : Op completedHilbert := unitaryOp U - Q * unitaryOp U
  have hG (j : ℕ) : let w := E.P (J j) v
      E.P (J j) (G w) = G w ∧ ‖G w‖ ≤ ε*‖w‖ := by
    intro w
    refine ⟨?_, (hBandPiece j).2.2⟩
    change E.P (J j) (U w - Q (U w)) = U w - Q (U w)
    have hComm := DFunLike.congr_fun (broad_square_energy_commute (c := c) (hJ j) R).eq.symm (U w)
    change E.P (J j) (Q (U w)) = Q (E.P (J j) (U w)) at hComm
    have hU : E.P (J j) (U w) = U w := (hParts j v).1
    rw [map_sub, hComm, hU]
  have hInputR : Q v = v := by
    calc
      Q v = Q (Sq.P (Iic r) v) := (congrArg Q hs).symm
      _ = Sq.P (Iic r) v := outer_projection_of_subset Sq measurableSet_Iic measurableSet_Iic
        (Iic_subset_Iic.mpr hr) v
      _ = v := hs
  have hGOff : G wOff = 0 := by
    change U wOff - Q (U wOff) = 0
    rw [hUOff, hSqPiece hD hInputR, sub_self]
  have hSquare := broad_spectral_parts E J hJ hApart G v hε hG hGOff
  have hNonnegative : E.nonnegative := (freeOrbit (base c).F c.quantum).positive
  have hPositive : E.P (Ici 0) v = v := by
    change E.P (Iio 0) = 0 at hNonnegative
    simpa only [hNonnegative, zero_apply, zero_add, compl_Iio] using
      outer_projection_compl E (measurableSet_Iio (a := (0 : ℝ))) v
  have hTrunc : E.P (Icc a b ∩ Ici 0) v = v := by
    rw [E.inter _ _ measurableSet_Icc measurableSet_Ici]
    change E.P (Icc a b) (E.P (Ici 0) v) = v
    rw [hPositive, hv]
  have hExpansion : Icc a b ∩ Ici (0 : ℝ) ⊆ Icc (a/2) (2*b) := by
    intro d hd
    change (a ≤ d ∧ d ≤ b) ∧ 0 ≤ d at hd
    change a/2 ≤ d ∧ d ≤ 2*b
    exact ⟨by linarith only [hd.1.1, hd.2], by linarith only [hd.1.2, hd.2]⟩
  have hPV : P v = v := by
    have h := outer_projection_of_subset E (measurableSet_Icc.inter measurableSet_Ici)
      measurableSet_Icc hExpansion v
    rwa [hTrunc] at h
  let T : Op completedHilbert := unitaryOp U - P * unitaryOp U
  have hT (j : ℕ) : let w := E.P (J j) v
      E.P (J j) (T w) = T w ∧ ‖T w‖ ≤ 0*‖w‖ := by
    intro w
    have hZero : T w = 0 := by
      change U w - P (U w) = 0
      rw [(hBandPiece j).1, sub_self]
    simp [hZero]
  have hTOff : T wOff = 0 := by
    have hComm : P wOff = E.P D (P v) :=
      DFunLike.congr_fun (projectionsCommute E
        (measurableSet_Icc (a := a/2) (b := 2*b)) hD).eq v
    change U wOff - P (U wOff) = 0
    rw [hUOff, hComm, hPV, sub_self]
  have hTBound := broad_spectral_parts E J hJ hApart T v (ε := 0) le_rfl hT hTOff
  have hTZero : T v = 0 := norm_le_zero_iff.mp (by simpa only [zero_mul] using hTBound)
  exact ⟨(sub_eq_zero.mp hTZero).symm, hPair, hSquare⟩

end QG.Scalar.Dynamics.Radiation
