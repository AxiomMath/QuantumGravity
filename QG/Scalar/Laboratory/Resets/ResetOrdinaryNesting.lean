import QG.Scalar.Laboratory.Resets.ResetOrdinarySplit
import QG.Scalar.BlackHoles.Records.Memory.Triangle
import QG.Scalar.Integration.Operations.Admission
import QG.Witness.MatrixEntries

/-! A fixed finite white head has the same full algebra in every ordinary
prefix containing it. Spectators can be regrouped without moving its operators. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel Boson Oscillator Approximation Recognition Records Witness

private theorem resetAssemble_join_left {m k : ℕ} (b : WhiteBasis) (p : Coord m) :
    Boson.assemble b (joinCoord p (0 : Coord k)).ofLp = Boson.assemble b p.ofLp := by
  unfold Boson.assemble
  rw [Fin.sum_univ_add]
  simp only [show ∀ i : Fin m, (joinCoord p (0 : Coord k)).ofLp (Fin.castAdd k i) = p.ofLp i
    from joinCoord_left p 0,
    show ∀ i : Fin k, (joinCoord p (0 : Coord k)).ofLp (Fin.natAdd m i) = 0
    from joinCoord_right p 0, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

private theorem resetPlane_join_left {m k : ℕ} (b : WhiteBasis) (q p : Coord m) :
    resetPlaneAmplitude b (WithLp.toLp 2 (joinCoord q (0 : Coord k), joinCoord p (0 : Coord k))) =
      resetPlaneAmplitude b (WithLp.toLp 2 (q,p)) := by
  unfold resetPlaneAmplitude
  change _ • configuration (Boson.assemble b (joinCoord p (0 : Coord k)).ofLp) +
    _ • configuration (Boson.assemble b (joinCoord q (0 : Coord k)).ofLp) =
      _ • configuration (Boson.assemble b p.ofLp) + _ • configuration (Boson.assemble b q.ofLp)
  rw [resetAssemble_join_left, resetAssemble_join_left]

private theorem split_left_unitary {X K H : Hilbert} (F : Split X K H) (U : Unitary X X) :
    F.left.pull (unitaryOp U) =
      unitaryOp (QG.Scalar.Integration.splitUnitary F U (LinearIsometryEquiv.refl ℂ K.E)) := by
  apply onTotal (pairTotal F)
  rintro ⟨a,y⟩
  rw [F.first]
  exact (QG.Scalar.Integration.splitUnitary_pair F U (LinearIsometryEquiv.refl ℂ K.E) a y).symm

/-- Two factorizations whose finite Weyls agree have identical induced
bounded operators on the carrier. The right Hilbert factors may differ. -/
theorem resetOrdinary_eq_left {n : ℕ} {K L H : Hilbert}
    (F : Split (oscillatorSpace n) K H) (E : Split (oscillatorSpace n) L H)
    (h : ∀ q p : Coord n,
      F.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) =
        E.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p))) (A : Op (oscillatorSpace n)) :
    F.left.pull A = E.left.pull A := by
  have cross (y : K.E) (z : L.E) :
      ∃ s : ℂ, ∀ a b : (oscillatorSpace n).E,
        ⟪F.pair a y, E.pair b z⟫_ℂ = s * ⟪a,b⟫_ℂ := by
    let f := pairWith F y
    let e := pairWith E z
    let T := f.adjoint.comp e
    have hcomm (q p : Coord n) (b : (oscillatorSpace n).E) :
        T (weylCoord 1 q p b) = weylCoord 1 q p (T b) := by
      let U : Unitary (oscillatorSpace n) (oscillatorSpace n) := weylCoord 1 q p
      let W := QG.Scalar.Integration.splitUnitary F U (LinearIsometryEquiv.refl ℂ K.E)
      have hf (a : (oscillatorSpace n).E) : W (F.pair a y) = F.pair (U a) y :=
        QG.Scalar.Integration.splitUnitary_pair F U _ a y
      have he (a : (oscillatorSpace n).E) : W (E.pair a z) = E.pair (U a) z := by
        have ht : unitaryOp W = E.left.pull (unitaryOp U) :=
          (split_left_unitary F U).symm.trans (h q p)
        have hp := DFunLike.congr_fun ht (E.pair a z)
        rw [E.first] at hp
        exact hp
      change T (U b) = U (T b)
      apply ext_inner_left ℂ
      intro a
      obtain ⟨v,rfl⟩ := U.surjective a
      change ⟪U v, f.adjoint (e (U b))⟫_ℂ = ⟪U v, U (f.adjoint (e b))⟫_ℂ
      simp only [ContinuousLinearMap.adjoint_inner_right, U.inner_map_map]
      change ⟪F.pair (U v) y, E.pair (U b) z⟫_ℂ = ⟪F.pair v y, E.pair b z⟫_ℂ
      rw [← hf, ← he, W.inner_map_map]
    obtain ⟨s, hs⟩ := weylCoord_commutant T hcomm
    refine ⟨s, fun a b => ?_⟩
    change ⟪f a, e b⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪a, T b⟫_ℂ = _
    have hb : T b = s • b := hs (show Osc n from b)
    rw [hb, inner_smul_right]
  apply onTotal (pairTotal E)
  rintro ⟨b,z⟩
  apply eqByTotal (pairTotal F)
  rintro ⟨a,y⟩
  obtain ⟨s, hs⟩ := cross y z
  change ⟪F.pair a y, F.left.pull A (E.pair b z)⟫_ℂ =
    ⟪F.pair a y, E.left.pull A (E.pair b z)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← pullAdjoint F.left.toOperation, F.first, E.first, hs, hs,
    ContinuousLinearMap.adjoint_inner_left]

/-- A larger ordinary prefix splits off the same head, with exact Gaussian
vacuum and full Weyls on both sides of the rebracketing. -/
theorem resetOrdinary_nested {H K : Hilbert} (S : Sectors H) (b : WhiteBasis) (m k : ℕ)
    (F : Split (oscillatorSpace (m+k)) K H) (v : K.E)
    (hv : F.pair (coordinateVacuum (m+k)) v = S.vac)
    (hF : ∀ z : PhaseSpace (m+k), F.left.pull
      (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z))) :
    ∃ (U : Hilbert) (C : Split (oscillatorSpace m) (oscillatorSpace k) (oscillatorSpace (m+k)))
      (B : Split (oscillatorSpace k) K U) (E : Split (oscillatorSpace m) U H),
      (∀ a s y, E.pair a (B.pair s y) = F.pair (C.pair a s) y) ∧
      E.pair (coordinateVacuum m) (B.pair (coordinateVacuum k) v) = S.vac ∧
      (∀ z : PhaseSpace m, E.left.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z))) ∧
      (∀ q p u v, C.left.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace k) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 (joinCoord q u) (joinCoord p v))) := by
  obtain ⟨C,hC,hCW⟩ := joinWeyl_split_dims m k
  obtain ⟨U,⟨B⟩⟩ := hasSplit (oscillatorSpace k) K
  obtain ⟨E,hE,hLeft,_,_⟩ := reassociateSplit_exists C F B
  refine ⟨U,C,B,E,hE,by rw [hE,hC,hv],fun z => ?_,hCW⟩
  have h0 : unitaryOp (H := oscillatorSpace k) (weylCoord 1 0 0) = 1 :=
    ContinuousLinearMap.ext (weylCoord_zero 1)
  have hW := hCW z.fst z.snd 0 0
  rw [h0, C.right.total, mul_one] at hW
  rw [hLeft,hW]
  have hh := hF (WithLp.toLp 2 (joinCoord z.fst (0 : Coord k),joinCoord z.snd (0 : Coord k)))
  change F.left.pull (unitaryOp (H := oscillatorSpace (m+k))
    (weylCoord 1 (joinCoord z.fst (0 : Coord k)) (joinCoord z.snd (0 : Coord k)))) =
      unitaryOp (S.displacement (resetPlaneAmplitude b
        (WithLp.toLp 2 (joinCoord z.fst (0 : Coord k), joinCoord z.snd (0 : Coord k))))) at hh
  rw [hh, resetPlane_join_left]
  rfl

end QG.Scalar.Laboratory
