import QG.Scalar.Laboratory.Resets.ResetWeylAxes
import QG.Scalar.Laboratory.Resets.PathResetOrdinaryChart
import QG.Scalar.Laboratory.Paths.PathGaugeSplit
import QG.Scalar.BlackHoles.Records.Memory.Triangle

/-! The ordinary selected factor realizes all stored Weyls and can be
transported to the original physical cut on the full field carrier. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Recognition Records Boson
open private pathLabel pathLabel_add pathLabel_phase from QG.Scalar.Laboratory.Paths.PathCCR
open private pathCoordinates pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket
open private pathCoordinates_single selectFieldCoordinates_single from QG.Scalar.Laboratory.Resets.ResetWeylAxes
open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor
open private split_left_mul from QG.Scalar.Laboratory.Paths.PathChannels

variable {c : Constants} {l : Layout} {r : ℝ} {H : Hilbert}
  (R : Reset l r c) (S : Sectors H)

private theorem pathLabel_single_reset (j : Paths.Slot) (t : ℝ) :
    pathLabel R (Pi.single j t) 0 = t • R.q j := by
  classical
  simp [pathLabel, Pi.single_apply, ite_smul]

private theorem pathLabel_single_load (j : Paths.Slot) (t : ℝ) :
    pathLabel R 0 (Pi.single j t) = t • legLoad l r j := by
  classical
  simp [pathLabel, Pi.single_apply, ite_smul]

private theorem pathLabel_ordinaryWeyl_mul (a b u v : Paths.Slot → ℝ) :
    unitaryOp (S.displacement (amplitude c.hbar (pathLabel R a b))) *
      unitaryOp (S.displacement (amplitude c.hbar (pathLabel R u v))) =
        cis ((∑ i, (a i * v i - b i * u i)) / 2) •
          unitaryOp (S.displacement (amplitude c.hbar (pathLabel R (a+u) (b+v)))) := by
  let z := pathLabel R a b
  let t := pathLabel R u v
  let f := amplitude c.hbar z
  let g := amplitude c.hbar t
  have h := S.displacement_mul (amplitude_valid c.quantum z) (amplitude_valid c.quantum t)
  have hφ := (phase_label c.quantum z t).trans (pathLabel_phase R a b u v)
  change ordinaryPhase f g = _ at hφ
  rw [pathLabel_add, amplitude_add_label]
  apply ContinuousLinearMap.ext
  intro x
  change S.displacement f (S.displacement g x) =
    cis ((∑ i, (a i * v i - b i * u i)) / 2) • S.displacement (f+g) x
  exact (h x).trans (congrArg (fun z : ℂ => z • S.displacement (f+g) x) hφ)

private abbrev AxisFamily := (Paths.Slot → ℝ) × (Paths.Slot → ℝ)

private theorem pathLabel_full_weyl {K : Hilbert} (F : Split pathMemory K H)
    (hp : ∀ j t, F.left.pull (unitaryOp (pathMemoryWeyl (Pi.single j t) 0)) =
      unitaryOp (S.displacement (amplitude c.hbar (t • R.q j))))
    (hq : ∀ j t, F.left.pull (unitaryOp (pathMemoryWeyl 0 (Pi.single j t))) =
      unitaryOp (S.displacement (amplitude c.hbar (t • legLoad l r j)))) :
    ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (S.displacement (amplitude c.hbar (pathLabel R a b))) := by
  let A (z : AxisFamily) := F.left.pull (unitaryOp (pathMemoryWeyl z.1 z.2))
  let B (z : AxisFamily) := unitaryOp (S.displacement (amplitude c.hbar (pathLabel R z.1 z.2)))
  let g (z t : AxisFamily) := cis ((∑ i, (z.1 i * t.2 i - z.2 i * t.1 i)) / 2)
  have hz : A 0 = B 0 := by
    have hB : pathLabel R 0 0 = 0 := by simp [pathLabel]
    change F.left.pull (unitaryOp (pathMemoryWeyl 0 0)) =
      unitaryOp (S.displacement (amplitude c.hbar (pathLabel R 0 0)))
    rw [hB, amplitude_zero_label, pathMemoryWeyl_zero]
    have hOne : unitaryOp (H := pathMemory) (LinearIsometryEquiv.refl ℂ pathMemory.E) = 1 := rfl
    rw [hOne, F.left.total]
    apply ContinuousLinearMap.ext
    exact fun x => (S.displacement_zero x).symm
  have hg (z t : AxisFamily) : g z t ≠ 0 := Complex.exp_ne_zero _
  have hA (z t : AxisFamily) : A z * A t = g z t • A (z+t) := by
    change F.left.pull _ * F.left.pull _ = _
    rw [← split_left_mul, pathMemoryWeyl_mul, map_smul]
    rfl
  have hB (z t : AxisFamily) : B z * B t = g z t • B (z+t) :=
    pathLabel_ordinaryWeyl_mul R S z.1 z.2 t.1 t.2
  have he := pathWeyl_eq_of_axes A B g hz hg hA hB
    (fun j t => (hp j t).trans (congrArg (fun z => unitaryOp (S.displacement (amplitude c.hbar z)))
      (pathLabel_single_reset R j t).symm))
    (fun j t => (hq j t).trans (congrArg (fun z => unitaryOp (S.displacement (amplitude c.hbar z)))
      (pathLabel_single_load R j t).symm))
  exact fun a b => congrFun he (a,b)

private theorem pathPrefixAxis_pull {n : ℕ} (i : Paths.Slot ↪ Fin n)
    (A : Split pathMemory (oscillatorSpace (n-4)) (oscillatorSpace n))
    (hW : ∀ (q p : Coord 4) (u v : Coord (n-4)),
      let E := selectFieldCoordinates (pathSlotIndex.toEmbedding.trans i)
      A.left.pull (unitaryOp (weylCoord 1 q p)) * A.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (E (joinCoord q u)) (E (joinCoord p v))))
    (j : Paths.Slot) (t : ℝ) :
    let d := t • EuclideanSpace.basisFun (Fin n) ℝ (i j)
    A.left.pull (unitaryOp (pathMemoryWeyl (Pi.single j t) 0)) = unitaryOp (weylCoord 1 0 d) ∧
    A.left.pull (unitaryOp (pathMemoryWeyl 0 (Pi.single j t))) = unitaryOp (weylCoord 1 d 0) := by
  let f := pathSlotIndex.toEmbedding.trans i
  let p := t • EuclideanSpace.basisFun (Fin 4) ℝ (pathSlotIndex.symm j)
  let d := t • EuclideanSpace.basisFun (Fin n) ℝ (i j)
  have h0 : pathCoordinates 0 = 0 := rfl
  have hd : selectFieldCoordinates f (joinCoord p 0) = d := by
    have h := selectFieldCoordinates_single f (pathSlotIndex.symm j) t
    change selectFieldCoordinates f (joinCoord p 0) =
      t • EuclideanSpace.basisFun (Fin n) ℝ (i (pathSlotIndex (pathSlotIndex.symm j))) at h
    rwa [pathSlotIndex.apply_symm_apply] at h
  have hP (q p : Coord 4) := hW q p 0 0
  have hT (q p : Coord 4) : A.left.pull (unitaryOp (weylCoord 1 q p)) =
      unitaryOp (weylCoord 1 (selectFieldCoordinates f (joinCoord q 0))
        (selectFieldCoordinates f (joinCoord p 0))) := by
    have h := hP q p
    have hId : unitaryOp (H := oscillatorSpace (n-4)) (weylCoord 1 0 0) = 1 :=
      ContinuousLinearMap.ext fun x => weylCoord_zero 1 x
    rwa [hId, A.right.total, mul_one] at h
  change A.left.pull (unitaryOp (weylCoord 1 (pathCoordinates 0) (pathCoordinates (Pi.single j t)))) = _ ∧
    A.left.pull (unitaryOp (weylCoord 1 (pathCoordinates (Pi.single j t)) (pathCoordinates 0))) = _
  rw [h0, pathCoordinates_single]
  refine ⟨?_, ?_⟩
  · simpa only [p, hd, joinCoord_zero, map_zero] using hT 0 p
  · simpa only [p, hd, joinCoord_zero, map_zero] using hT p 0

/-- Reassociate the ordinary prefix split using the metaplectic alignment.
The induced four-slot field split carries every original Weyl. -/
theorem pathReset_prefixSplit {n : ℕ} {K : Hilbert}
    (F : Split (oscillatorSpace n) K H) (V : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (i : Paths.Slot ↪ Fin n)
    (A : Split pathMemory (oscillatorSpace (n-4)) (oscillatorSpace n))
    (hW : ∀ (q p : Coord 4) (u v : Coord (n-4)),
      let E := selectFieldCoordinates (pathSlotIndex.toEmbedding.trans i)
      A.left.pull (unitaryOp (weylCoord 1 q p)) * A.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (E (joinCoord q u)) (E (joinCoord p v))))
    (hChart : ∀ (j : Paths.Slot) (t : ℝ),
      let d := t • EuclideanSpace.basisFun (Fin n) ℝ (i j)
      F.left.pull (pullOp V (unitaryOp (weylCoord 1 0 d))) =
        unitaryOp (S.displacement (amplitude c.hbar (t • R.q j))) ∧
      F.left.pull (pullOp V (unitaryOp (weylCoord 1 d 0))) =
        unitaryOp (S.displacement (amplitude c.hbar (t • legLoad l r j)))) :
    ∃ (U : Hilbert) (B : Split (oscillatorSpace (n-4)) K U) (E : Split pathMemory U H),
      (∀ a s t, E.pair a (B.pair s t) =
        F.pair (V.symm (A.pair a s)) t) ∧
      ∀ a b, E.left.pull (unitaryOp (pathMemoryWeyl a b)) =
        unitaryOp (S.displacement (amplitude c.hbar (pathLabel R a b))) := by
  obtain ⟨U, ⟨B⟩⟩ := hasSplit (oscillatorSpace (n-4)) K
  obtain ⟨E, hE, hLeft, _, _⟩ := reassociateSplit_exists (transportSplit A V) F B
  have hu (P : Op pathMemory) :
      (transportSplit A V).left.pull P = pullOp V (A.left.pull P) := by
    apply ContinuousLinearMap.ext
    intro z
    exact transported_apply V A.left P z
  refine ⟨U, B, E, hE, pathLabel_full_weyl R S E ?_ ?_⟩
  · intro j t
    rw [hLeft, hu, (pathPrefixAxis_pull i A hW j t).1]
    exact (hChart j t).1
  · intro j t
    rw [hLeft, hu, (pathPrefixAxis_pull i A hW j t).2]
    exact (hChart j t).2

end QG.Scalar.Laboratory
