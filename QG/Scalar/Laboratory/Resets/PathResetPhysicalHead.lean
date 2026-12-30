import QG.Scalar.Laboratory.Resets.PathResetFixedHeadCarrier

/-! The physical path reset in the original ordinary field and memory split. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Recognition Records Boson Submodule Set
open Geometry.PriorGaussian
open private pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket
open private pathLabel from QG.Scalar.Laboratory.Paths.PathCCR
open private scaling_displacement from QG.Scalar.Laboratory.Paths.PathGaugeSplit
open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor
open private pathRot from QG.Scalar.Laboratory.Paths.PathPhysicalRotation
open private joinedPrefix_rotation joinedPrefixSplit_exists from QG.Scalar.Laboratory.Resets.PathResetJoinedCarrier

private theorem pathPhysicalRotation_eq_of_pair {c : Constants} {x : Realized c} {U Y : Hilbert}
    (E E' : Split pathMemory U x.H) (J : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4 + 4)))
    (hPair : ∀ a s, E.pair a s = E'.pair a s) (θ : Paths.Slot → ℝ) :
    pathPhysicalRotation E J D θ = pathPhysicalRotation E' J D θ := by
  let B := pathRebracket E J D
  let B' := pathRebracket E' J D
  have h (z : (oscillatorSpace (4 + 4)).E) (s : U.E) : B.pair z s = B'.pair z s := by
    have he : pairWith B s = pairWith B' s := by
      apply onTotal (pairTotal D)
      rintro ⟨a,u⟩
      change B.pair (D.pair a u) s = B'.pair (D.pair a u) s
      rw [pathRebracket_pair, pathRebracket_pair, hPair]
    exact DFunLike.congr_fun he z
  apply unitaryOnTotal (pairTotal B)
  rintro ⟨z,s⟩
  change pathLiftRotation B (pathRot θ) (B.pair z s) =
    pathLiftRotation B' (pathRot θ) (B.pair z s)
  calc
    _ = B'.pair (pathRot θ z) s := (pathLiftRotation_pair B _ z s).trans (h _ s)
    _ = _ := by rw [h z s, pathLiftRotation_pair]

/-- The reset split implements all physical path displacements. Transport
to the comoving field coordinates gives exactly the selected head
rotation on the original ordinary field and memory, with its spectator.
The ordinary factors and both joined carriers are fixed for all positive
physical scales. -/
theorem pathReset_physicalHead {c : Constants} {x : Realized c}
    {l : Layout} {r : ℝ} {Y : Hilbert}
    (w : Field x) (R : Reset l r c) (A : Shear c)
    (S : Sectors x.H) (e b : WhiteBasis) (n : ℕ)
    (hc : x.θ.boundary = A.boundary S e)
    (J : Split x.H pathMemory Y)
    (hspan : ∀ j : Paths.Slot, let K := span ℝ (b '' Iio n)
      shift (amplitude c.hbar (R.q j)) ∈ K ∧
      resetMomentum (amplitude c.hbar (R.q j)) ∈ K ∧
      resetMomentum (amplitude c.hbar (legLoad l r j)) ∈ K) :
    ∃ (K U : Hilbert) (F : Split (oscillatorSpace n) K x.H) (v : K.E)
      (e₀ : Coord n ≃L[ℝ] Coord n) (M : Coord n →L[ℝ] Coord n) (i : Paths.Slot ↪ Fin n)
      (C : Split (oscillatorSpace n) pathMemory (oscillatorSpace (n + 4)))
      (D : Split pathMemory pathMemory (oscillatorSpace (4 + 4)))
      (Q₀ : Split (oscillatorSpace (n + 4)) K Y),
      let V := ((quadraticPhase (-1) M).symm.trans (linearChange e₀)).trans
        (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
      let axes := pathSlotIndex.toEmbedding.trans i
      M.adjoint = M ∧ ‖v‖ = 1 ∧ F.pair (coordinateVacuum n) v = S.vac ∧
      (∀ z : PhaseSpace n, F.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z))) ∧
      C.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n + 4) ∧
      (∀ (q p : Coord n) (u v : Coord 4),
        C.left.pull (unitaryOp (weylCoord 1 q p)) * C.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v))) ∧
      D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4 + 4) ∧
      (∀ q p u v : Coord 4,
        D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v))) ∧
      (∀ a k u, Q₀.pair (C.pair a u) k = J.pair (F.pair a k) u) ∧
      ∀ (L : ℝ) (hL : 0 < L),
        let T := (S.scaling L).trans ((pathSelectedGauge S A hL b n (-1 / c.hbar)).trans x.J)
        ∃ Ephys : Split pathMemory U x.H,
          (∀ a b, Ephys.left.pull (unitaryOp (pathMemoryWeyl a b)) =
            unitaryOp (displacement w R L a b)) ∧
          ∀ θ : Paths.Slot → ℝ,
            pathPhysicalRotation (transportSplit Ephys T) J D θ =
              pathLiftRotation Q₀ (resetSelectedHead C V axes (θ ∘ pathSlotIndex)) := by
  obtain ⟨K,F,v,e₀,M,i,hM,hv,hVac,hF,hChart⟩ := pathReset_ordinaryChart_factors S R b n hspan
  let V : Unitary (oscillatorSpace n) (oscillatorSpace n) :=
    ((quadraticPhase (-1) M).symm.trans (linearChange e₀)).trans
      (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
  let axes := pathSlotIndex.toEmbedding.trans i
  obtain ⟨C,hC,hCW⟩ := joinWeyl_split_dims n 4
  obtain ⟨D,hD,hDW⟩ := joinWeyl_split 4
  obtain ⟨P,_,hPW,hP⟩ := selectedReset_joined axes C hC hCW D hD hDW
  obtain ⟨U,B,E,hE,hW⟩ := pathReset_prefixSplit R S F V i P hPW hChart
  let I : Unitary x.H x.H := LinearIsometryEquiv.refl ℂ x.H.E
  obtain ⟨Q,hQ,hRot⟩ := joinedPrefix_rotation (x := x) F V I J i C D P B E hE hP
  obtain ⟨Q₀,hQ₀⟩ := joinedPrefixSplit_exists F J C
    (LinearIsometryEquiv.refl ℂ (oscillatorSpace n).E) I
  refine ⟨K,U,F,v,e₀,M,i,C,D,Q₀,hM,hv,hVac,hF,hC,hCW,hD,hDW,hQ₀,?_⟩
  intro L hL
  let g := pathSelectedGauge S A hL b n (-1 / c.hbar)
  let T := (S.scaling L).trans (g.trans x.J)
  let Ephys := transportSplit E T.symm
  refine ⟨Ephys, ?_, ?_⟩
  · have hg := pathSelectedGauge_cut w R hL A S e b n hc (fun j => (hspan j).1)
    intro a b
    apply ContinuousLinearMap.ext
    intro z
    let f := amplitude c.hbar (pathLabel R a b)
    have h (v : x.H.E) : displacement w R L a b (T v) = T (S.displacement f v) := by
      change displacement w R L a b (x.J (g (S.scaling L v))) =
        x.J (g (S.scaling L (S.displacement f v)))
      rw [hg a b, g.symm_apply_apply, scaling_displacement S hL (amplitude_valid c.quantum _)]
    change (transportSplit E T.symm).left.pull (unitaryOp (pathMemoryWeyl a b)) z =
      displacement w R L a b z
    rw [transportSplit, transported_apply, hW]
    change T (S.displacement f (T.symm z)) = displacement w R L a b z
    rw [← h, T.apply_symm_apply]
  · intro θ
    have hPair (a : pathMemory.E) (s : U.E) :
        (transportSplit Ephys T).pair a s = (transportSplit E I.symm).pair a s := by
      change T.symm (T (E.pair a s)) = E.pair a s
      exact T.symm_apply_apply _
    exact (pathPhysicalRotation_eq_of_pair _ _ J D hPair θ).trans
      ((hRot θ).trans (resetSelectedHead_chartChange F J C V Q Q₀ hQ hQ₀ axes (θ ∘ pathSlotIndex)))

end QG.Scalar.Laboratory
