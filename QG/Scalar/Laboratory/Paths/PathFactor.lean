import QG.Approximation.Symbols.Axes
import QG.Scalar.Fields.Operators.HermiteAxes
import QG.Scalar.Fields.Operators.PlaneCopy
import QG.Scalar.Laboratory.Paths.PathFieldPlane
import QG.Scalar.Laboratory.Paths.PathPacket
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! The Schrödinger factor of the physical four-slot displacement. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Oscillator Approximation Recognition Witness Fields

variable {H K : Hilbert} {n g s : ℕ}

private theorem quarter_symplectic (a b : PhaseSpace n) :
    ⟪quarter (quarter a), quarter b⟫_ℝ = ⟪quarter a, b⟫_ℝ := by
  rw [quarter_sq, inner_neg_left, real_inner_comm (quarter b) a, quarter_skew b a, neg_neg]

private theorem quarter_continuous : Continuous (quarter : PhaseSpace n → PhaseSpace n) := by
  have h : Continuous (fun a : PhaseSpace n => (-a.snd, a.fst)) :=
    (WithLp.continuous_snd 2 (Coord n) (Coord n)).neg.prodMk
      (WithLp.continuous_fst 2 (Coord n) (Coord n))
  exact (WithLp.prod_continuous_toLp 2 (Coord n) (Coord n)).comp h

/-- The quarter turn converts PlaneCopy's labelled coordinates to position
and momentum in the order used by the memory displacement. -/
private def rotatedAction (A : PlaneAction H n) : PlaneAction H n where
  W a := A.W (quarter a)
  zero v := by rw [map_zero, A.zero]
  cont v := (A.cont v).comp quarter_continuous
  mul a b v := by rw [A.mul, ← map_add, quarter_symplectic]

private theorem split_copy (A : PlaneAction H (g + s)) (B : Resolution g s)
    (U : K.E ≃ₗᵢ[ℂ] Osc (g + s)) (ht : Total (Approximation.ket one_pos B U)) :
    ∃ J : Split K A.spectator H,
      (∀ z, J.left.pull (unitaryOp (disp one_pos B U z)) =
        unitaryOp (A.W (PlaneAction.point B z))) ∧
      ∀ u v, J.pair u v = A.copy B U v u := by
  obtain ⟨M, ⟨J⟩⟩ := hasSplit K A.spectator
  have hcopy : Total (fun p : K.E × A.spectator.E => A.copy B U p.2 p.1) := by
    apply (totalSpan _).mpr
    refine (A.orbit_total_labels B).mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨z, v⟩, rfl⟩
    exact ⟨(Approximation.ket one_pos B U z, v), A.copy_ket B U ht v z⟩
  obtain ⟨V, hV⟩ := totalEquiv hcopy (pairTotal J) (Matrix.ext (fun p q => by
    rw [Matrix.gram_apply, Matrix.gram_apply, A.copy_inner B U ht, J.inner]))
  let D := Records.transportSplit J V
  have hpair (u : K.E) (v : A.spectator.E) : D.pair u v = A.copy B U v u :=
    V.symm_apply_eq.mpr (hV (u, v)).symm
  refine ⟨D, fun z => onTotal (pairTotal D) ?_, hpair⟩
  rintro ⟨u, v⟩
  rw [D.first, hpair, hpair]
  exact A.intertwine B U ht v z u

private def slotCoordinates (a : Paths.Slot → ℝ) : Coord 4 :=
  WithLp.toLp 2 (a ∘ (Fintype.equivFin Paths.Slot).symm)

private theorem slotCoordinates_apply (a : Paths.Slot → ℝ) (i : Paths.Slot) :
    slotCoordinates a (Fintype.equivFin Paths.Slot i) = a i :=
  congrArg a ((Fintype.equivFin Paths.Slot).symm_apply_apply i)

private theorem quarter_point (B : Resolution g s) (z : Label) :
    quarter (PlaneAction.point B z) = WithLp.toLp 2 (B.project z.1, B.project z.2) := by
  change WithLp.toLp 2 (- -B.project z.1, B.project z.2) = _
  rw [neg_neg]

private theorem physicalPath_point {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
    (w : Field x) (R : Reset l r c) (hL : 0 < L) (B : Resolution 4 0) (z : Label)
    (a b : Paths.Slot → ℝ) (hq : B.project z.1 = slotCoordinates b)
    (hp : B.project z.2 = slotCoordinates a) :
    (rotatedAction (physicalPathPlane w R hL)).W (PlaneAction.point B z) =
      displacement w R L a b := by
  have hpoint : (quarter (PlaneAction.point B z) : PhaseSpace 4) =
      WithLp.toLp 2 (slotCoordinates b, slotCoordinates a) :=
    (quarter_point B z).trans (congrArg (WithLp.toLp 2) (Prod.ext hq hp))
  calc
    _ = (physicalPathPlane w R hL).W (WithLp.toLp 2 (slotCoordinates b, slotCoordinates a)) :=
      congrArg (physicalPathPlane w R hL).W hpoint
    _ = _ := by
      change displacement w R L
        (fun i => slotCoordinates a (Fintype.equivFin Paths.Slot i))
        (fun i => slotCoordinates b (Fintype.equivFin Paths.Slot i)) = _
      simp only [slotCoordinates_apply]

/-- For each reset and positive scale the actual field displacement is the left
action of the canonical four-slot Schrödinger memory on the whole carrier. -/
theorem physicalPath_split {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
    (w : Field x) (R : Reset l r c) (hL : 0 < L) :
    ∃ (S : Hilbert) (J : Split pathMemory S x.H), ∀ a b,
      J.left.pull (unitaryOp (pathMemoryWeyl a b)) =
        unitaryOp (displacement w R L a b) := by
  obtain ⟨m, hm⟩ := dense_axes
  let B := splitResolution m hm 4 0
  let U : pathMemory.E ≃ₗᵢ[ℂ] Osc (4 + 0) := LinearIsometryEquiv.refl ℂ _
  let A := rotatedAction (physicalPathPlane w R hL)
  have ht := hermiteKet_total one_pos B U
  obtain ⟨J, hJ, _⟩ := split_copy A B U ht
  refine ⟨A.spectator, J, ?_⟩
  intro a b
  let z : Label := (writeSlice B (slotCoordinates b), writeSlice B (slotCoordinates a))
  have hq : B.project z.1 = slotCoordinates b := project_written B _
  have hp : B.project z.2 = slotCoordinates a := project_written B _
  have hd : disp one_pos B U z = pathMemoryWeyl a b := by
    apply LinearIsometryEquiv.ext
    intro u
    change weylCoord 1 (B.project z.1) (B.project z.2) u =
      weylCoord 1 (slotCoordinates b) (slotCoordinates a) u
    rw [hq, hp]
  have hw : A.W (PlaneAction.point B z) = displacement w R L a b :=
    physicalPath_point w R hL B z a b hq hp
  calc
    _ = J.left.pull (unitaryOp (disp one_pos B U z)) :=
      congrArg (fun (V : Unitary pathMemory pathMemory) => J.left.pull (unitaryOp V)) hd.symm
    _ = unitaryOp (A.W (PlaneAction.point B z)) := hJ z
    _ = _ := congrArg unitaryOp hw

end QG.Scalar.Laboratory
