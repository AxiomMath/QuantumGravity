import QG.Scalar.Laboratory.Resets.PathResetPrefixSplit
import QG.Scalar.Laboratory.Paths.PathComovingGauge

/-! The ordinary joined prefix and the original field-memory rotation use
the same spectator and agree on the whole joined carrier. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Recognition Records Boson
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket
open private pathAngles pathRot from QG.Scalar.Laboratory.Paths.PathPhysicalRotation

private theorem total_of_surjective {E : Hilbert} {ι : Type} {f : ι → E.E}
    (hf : Function.Surjective f) : Total f := by
  rw [totalSpan, Set.range_eq_univ.mpr hf, Submodule.span_univ, Submodule.top_coe]
  exact dense_univ

private theorem joinedPrefixSplit_exists {A M K H G Y : Hilbert}
    (F : Split A K H) (J : Split H M Y) (C : Split A M G)
    (V : Unitary A A) (T : Unitary H H) :
    ∃ Q : Split G K Y, ∀ a k m,
      Q.pair (C.pair a m) k = J.pair (T (F.pair (V.symm a) k)) m := by
  obtain ⟨Z, ⟨B⟩⟩ := hasSplit G K
  let f (z : (A.E × K.E) × M.E) := J.pair (T (F.pair (V.symm z.1.1) z.1.2)) z.2
  let g (z : (A.E × K.E) × M.E) := B.pair (C.pair z.1.1 z.2) z.1.2
  let F' : Split A K H := transportSplit F T.symm
  have hM : Total (@id M.E) := total_of_surjective (E := M) Function.surjective_id
  have hF' := pair_total_of_total J (pairTotal F') hM
  have hf : Total f := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp hF').mono
    apply Submodule.span_mono
    rintro _ ⟨⟨⟨a,k⟩,m⟩,rfl⟩
    refine ⟨((V a,k),m), ?_⟩
    change J.pair (T (F.pair (V.symm (V a)) k)) m = J.pair (T.symm.symm (F.pair a k)) m
    rw [V.symm_apply_apply, LinearIsometryEquiv.symm_symm]
  have hg : Total g := by
    have hb := pair_total_of_total B (pairTotal C) (total_of_surjective (E := K) Function.surjective_id)
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp hb).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨⟨a,m⟩,k⟩,rfl⟩
    exact ⟨((a,k),m),rfl⟩
  have hgram : Matrix.gram ℂ f = Matrix.gram ℂ g := Matrix.ext fun u v => by
    rw [Matrix.gram_apply, Matrix.gram_apply]
    dsimp only [f,g]
    rw [J.inner, T.inner_map_map, F.inner, V.symm.inner_map_map, B.inner, C.inner]
    ring
  obtain ⟨U,hU⟩ := totalEquiv hf hg hgram
  exact ⟨transportSplit B U, fun a k m => U.symm_apply_eq.mpr (hU ((a,k),m)).symm⟩

private theorem joinedPrefix_rotation {c : Constants} {x : Realized c} {n : ℕ} {K Y U : Hilbert}
    (F : Split (oscillatorSpace n) K x.H) (V : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (T : Unitary x.H x.H) (J : Split x.H pathMemory Y) (i : Paths.Slot ↪ Fin n)
    (C : Split (oscillatorSpace n) pathMemory (oscillatorSpace (n+4)))
    (D : Split pathMemory pathMemory (oscillatorSpace (4+4)))
    (A : Split pathMemory (oscillatorSpace (n-4)) (oscillatorSpace n))
    (B : Split (oscillatorSpace (n-4)) K U) (E : Split pathMemory U x.H)
    (hE : ∀ a s k, E.pair a (B.pair s k) = F.pair (V.symm (A.pair a s)) k)
    (hRot : ∀ θ, coordinateUnitary (selectedResetRotation (pathSlotIndex.toEmbedding.trans i) θ) =
      pathLiftRotation (pathRebracket A C D) (coordinateUnitary (resetCoordinateRotation θ))) :
    ∃ Q : Split (oscillatorSpace (n+4)) K Y,
      (∀ a k m, Q.pair (C.pair a m) k = J.pair (T (F.pair (V.symm a) k)) m) ∧
      ∀ θ : Paths.Slot → ℝ,
        pathPhysicalRotation (transportSplit E T.symm) J D θ =
          pathLiftRotation Q (coordinateUnitary (selectedResetRotation
            (pathSlotIndex.toEmbedding.trans i) (pathAngles θ))) := by
  obtain ⟨Q, hQ⟩ := joinedPrefixSplit_exists F J C V T
  let P := pathRebracket A C D
  let N := pathRebracket (transportSplit E T.symm) J D
  have hPair (v : (oscillatorSpace (4+4)).E) (s : (oscillatorSpace (n-4)).E) (k : K.E) :
      N.pair v (B.pair s k) = Q.pair (P.pair v s) k := by
    have h : pairWith N (B.pair s k) =
        (pairWith Q k).comp (pairWith P s) := by
      apply onTotal (pairTotal D)
      rintro ⟨a,m⟩
      change N.pair (D.pair a m) (B.pair s k) = Q.pair (P.pair (D.pair a m) s) k
      rw [pathRebracket_pair, pathRebracket_pair, hQ]
      exact congrArg (fun w => J.pair (T w) m) (hE a s k)
    exact DFunLike.congr_fun h v
  refine ⟨Q, hQ, fun θ => ?_⟩
  apply unitaryOnTotal (pair_total_of_total N (total_of_surjective (E := oscillatorSpace (4+4)) Function.surjective_id) (pairTotal B))
  rintro ⟨v,s,k⟩
  let Uθ : Unitary (oscillatorSpace (n+4)) (oscillatorSpace (n+4)) :=
    coordinateUnitary (selectedResetRotation (pathSlotIndex.toEmbedding.trans i) (pathAngles θ))
  have hθ : Uθ = pathLiftRotation P (pathRot θ) := hRot (pathAngles θ)
  change pathLiftRotation N (pathRot θ) (N.pair v (B.pair s k)) =
    pathLiftRotation Q Uθ (N.pair v (B.pair s k))
  calc
    _ = Q.pair (P.pair (pathRot θ v) s) k :=
      (pathLiftRotation_pair N (pathRot θ) v (B.pair s k)).trans (hPair _ _ _)
    _ = Q.pair (Uθ (P.pair v s)) k := by rw [hθ, pathLiftRotation_pair]
    _ = _ := by rw [hPair, pathLiftRotation_pair]


open private pathLabel from QG.Scalar.Laboratory.Paths.PathCCR
open private scaling_displacement from QG.Scalar.Laboratory.Paths.PathGaugeSplit
open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor
open Submodule Set

/-- The complete physical reset uses the selected ordinary coordinates of
the same field prefix. Its spectator is the original orthogonal complement
of that prefix. The physical Weyls and the joined rotation use one cut
gauge and one field-memory identification at every angle. -/
theorem physicalPath_joinedPrefix {c : Constants} {x : Realized c}
    {l : Layout} {r L : ℝ} {Y : Hilbert}
    (w : Field x) (R : Reset l r c) (hL : 0 < L) (A : Shear c)
    (S : Sectors x.H) (e b : WhiteBasis) (n : ℕ)
    (hc : x.θ.boundary = A.boundary S e)
    (J : Split x.H pathMemory Y)
    (hspan : ∀ i : Paths.Slot, let K := span ℝ (b '' Iio n)
      shift (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ K) :
    ∃ (K U : Hilbert) (F : Split (oscillatorSpace n) K x.H)
      (E : Split pathMemory U x.H) (v : K.E)
      (V : Unitary (oscillatorSpace n) (oscillatorSpace n)) (i : Paths.Slot ↪ Fin n)
      (C : Split (oscillatorSpace n) pathMemory (oscillatorSpace (n+4)))
      (D : Split pathMemory pathMemory (oscillatorSpace (4+4)))
      (Q : Split (oscillatorSpace (n+4)) K Y),
      let g := pathSelectedGauge S A hL b n (-1 / c.hbar)
      let T := (S.scaling L).trans (g.trans x.J)
      let Ephys := transportSplit E T.symm
      ‖v‖ = 1 ∧ F.pair (coordinateVacuum n) v = S.vac ∧
      (∀ a b, E.left.pull (unitaryOp (pathMemoryWeyl a b)) =
        unitaryOp (S.displacement (amplitude c.hbar (∑ j, (a j • R.q j + b j • legLoad l r j))))) ∧
      (∀ a b, Ephys.left.pull (unitaryOp (pathMemoryWeyl a b)) =
        unitaryOp (displacement w R L a b)) ∧
      (∀ a k m, Q.pair (C.pair a m) k = J.pair (T (F.pair (V.symm a) k)) m) ∧
      D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4) ∧
      (∀ q p u v : Coord 4,
        D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v))) ∧
      ∀ θ : Paths.Slot → ℝ, pathPhysicalRotation Ephys J D θ =
        pathLiftRotation Q (coordinateUnitary (selectedResetRotation
          (pathSlotIndex.toEmbedding.trans i) (θ ∘ pathSlotIndex))) := by
  obtain ⟨K,F,v,V,i,hv,hVac,hF⟩ := pathReset_ordinaryChart S R b n hspan
  let g := pathSelectedGauge S A hL b n (-1 / c.hbar)
  have hg := pathSelectedGauge_cut w R hL A S e b n hc (fun j => (hspan j).1)
  let T := (S.scaling L).trans (g.trans x.J)
  obtain ⟨C,hC,hCW⟩ := joinWeyl_split_dims n 4
  obtain ⟨D,hD,hDW⟩ := joinWeyl_split 4
  obtain ⟨P,_,hPW,hP⟩ := selectedReset_joined (pathSlotIndex.toEmbedding.trans i) C hC hCW D hD hDW
  obtain ⟨U,B,E,hE,hW⟩ := pathReset_prefixSplit R S F V i P hPW hF
  obtain ⟨Q,hQ,hRot⟩ := joinedPrefix_rotation (x := x) F V T J i C D P B E hE hP
  refine ⟨K,U,F,E,v,V,i,C,D,Q,hv,hVac,hW,?_,hQ,hD,hDW,hRot⟩
  intro a b
  apply ContinuousLinearMap.ext
  intro z
  let f := amplitude c.hbar (pathLabel R a b)
  have h : displacement w R L a b (T (T.symm z)) =
      T (S.displacement f (T.symm z)) := by
    change displacement w R L a b (x.J (g (S.scaling L (T.symm z)))) =
      x.J (g (S.scaling L (S.displacement f (T.symm z))))
    have he := hg a b (g (S.scaling L (T.symm z)))
    change displacement w R L a b (x.J (g (S.scaling L (T.symm z)))) =
      x.J (g (S.displacement (dilate L f) (g.symm (g (S.scaling L (T.symm z)))))) at he
    rw [he, g.symm_apply_apply, scaling_displacement S hL (amplitude_valid c.quantum _)]
  change (transportSplit E T.symm).left.pull (unitaryOp (pathMemoryWeyl a b)) z =
    displacement w R L a b z
  rw [transportSplit, transported_apply, hW]
  change T (S.displacement f (T.symm z)) = displacement w R L a b z
  exact h.symm.trans (congrArg (displacement w R L a b) (T.apply_symm_apply z))

end QG.Scalar.Laboratory
