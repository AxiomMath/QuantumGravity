import QG.Scalar.Laboratory.Resets.ResetOrdinarySpectator
import QG.Scalar.Laboratory.Paths.PathStored
import QG.Scalar.Laboratory.Resets.JoinedHermite

/-! Independence of the existing stored blank from the choice of spectator coordinates. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Recognition Witness
open private pathCoordinates pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite
open private pathSwapVector pathSwapVector_norm from QG.Scalar.Laboratory.Paths.PathStored

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}

/-- The same physical reset Weyls determine the exact stored state on a
fixed original field-memory join, independently of the spectator chart. -/
theorem pathStored_eq_of_resetWeyls (w : Field x) (R : Reset l r c)
    {K E Y : Hilbert} (F : Split pathMemory K x.H) (F' : Split pathMemory E x.H)
    (J : Split x.H pathMemory Y)
    (hF : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (displacement w R L a b))
    (hF' : ∀ a b, F'.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (displacement w R L a b)) :
    pathStored_of_field_split w R F J hF = pathStored_of_field_split w R F' J hF' := by
  have hs : Function.Surjective pathCoordinates := by
    intro u
    refine ⟨fun i => u (pathSlotIndex.symm i), ?_⟩
    ext i
    change u (pathSlotIndex.symm (pathSlotIndex i)) = u i
    rw [Equiv.symm_apply_apply]
  have hW (q p : Coord 4) :
      F.left.pull (unitaryOp (H := pathMemory) (weylCoord 1 q p)) =
        F'.left.pull (unitaryOp (H := pathMemory) (weylCoord 1 q p)) := by
    obtain ⟨b,rfl⟩ := hs q
    obtain ⟨a,rfl⟩ := hs p
    exact (hF a b).trans (hF' a b).symm
  obtain ⟨V,hV⟩ := resetOrdinary_spectator F F' hW (coordinateVacuum 4)
    ((cBasis 4).orthonormal.norm_eq_one 0)
  have hSwap : pathTensorSwap F J = pathTensorSwap F' J := by
    apply unitaryOnTotal (pathTripleTotal F J)
    rintro ⟨a,y,b⟩
    change pathTensorSwap F J (J.pair (F.pair a y) b) = pathTensorSwap F' J (J.pair (F.pair a y) b)
    rw [pathTensorSwap_pair F J, ← hV a y, pathTensorSwap_pair F' J]
    exact congrArg (fun v => J.pair v a) (hV b y).symm
  have hVec : pathSwapVector R F J = pathSwapVector R F' J :=
    congrArg (fun U : Unitary Y Y => U (J.pair x.o (pathPacketVector R))) hSwap
  have hp : (⟨pathSwapVector R F J, pathSwapVector_norm R F J⟩ : {u : Y.E // ‖u‖ = 1}) =
      ⟨pathSwapVector R F' J, pathSwapVector_norm R F' J⟩ := Subtype.ext hVec
  have hd := congrArg (fun u : {u : Y.E // ‖u‖ = 1} => Density.pure u.1 u.2) hp
  unfold pathStored_of_field_split
  congr 1

end QG.Scalar.Laboratory
