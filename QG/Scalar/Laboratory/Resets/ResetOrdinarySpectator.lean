import QG.Scalar.Laboratory.Resets.ResetOrdinaryNesting

/-! Common finite Weyls determine the same spectator identification. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Witness Recognition Records Boson
open scoped Topology

private theorem resetPairSlice {X K H : Hilbert} (F : Split X K H)
    (g a : X.E) (y : K.E) :
    (pairWith (swapLegs F) g).adjoint (F.pair a y) = ⟪g,a⟫_ℂ • y := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
  change ⟪F.pair g z, F.pair a y⟫_ℂ = _
  exact F.inner _ _ _ _

private theorem resetPairRank {X K H : Hilbert} (F : Split X K H) (a g : X.E) :
    F.left.pull (InnerProductSpace.rankOne ℂ a g) =
      (pairWith (swapLegs F) a).comp (pairWith (swapLegs F) g).adjoint := by
  apply onTotal (pairTotal F)
  rintro ⟨b,y⟩
  change F.left.pull (InnerProductSpace.rankOne ℂ a g) (F.pair b y) =
    pairWith (swapLegs F) a ((pairWith (swapLegs F) g).adjoint (F.pair b y))
  rw [F.first, resetPairSlice, map_smul]
  change F.pair (⟪g,b⟫_ℂ • a) y = ⟪g,b⟫_ℂ • F.pair a y
  exact (pairWith F y).map_smul _ _

/-- The common ordinary finite Weyls fix all vectors of the finite left
factor. The change between the right factors is one unitary independent of
the left state. -/
theorem resetOrdinary_spectator {n : ℕ} {K L H : Hilbert}
    (F : Split (oscillatorSpace n) K H) (E : Split (oscillatorSpace n) L H)
    (h : ∀ q p : Coord n,
      F.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) =
        E.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)))
    (g : (oscillatorSpace n).E) (hg : ‖g‖ = 1) :
    ∃ U : Unitary K L, ∀ a y, E.pair a (U y) = F.pair a y := by
  let f := pairWith (swapLegs F) g
  let e := pairWith (swapLegs E) g
  let T := e.adjoint.comp f
  have hi : ⟪g,g⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; simp
  have hp (y : K.E) : e (T y) = f y := by
    change (e.comp e.adjoint) (F.pair g y) = F.pair g y
    change ((pairWith (swapLegs E) g).comp (pairWith (swapLegs E) g).adjoint)
        (F.pair g y) = F.pair g y
    rw [← resetPairRank, ← resetOrdinary_eq_left F E h, F.first]
    change F.pair (⟪g,g⟫_ℂ • g) y = F.pair g y
    rw [hi, one_smul]
  have hT (y : K.E) : ‖T y‖ = ‖y‖ := by
    have hn := congrArg norm (hp y)
    change ‖E.pair g (T y)‖ = ‖F.pair g y‖ at hn
    simpa only [pairNorm, hg, one_mul] using hn
  let V : K.E →ₗᵢ[ℂ] L.E := ⟨T.toLinearMap, hT⟩
  have hV : Function.Surjective V := by
    intro z
    refine ⟨f.adjoint (e z), ?_⟩
    change e.adjoint ((f.comp f.adjoint) (E.pair g z)) = z
    change e.adjoint (((pairWith (swapLegs F) g).comp
      (pairWith (swapLegs F) g).adjoint) (E.pair g z)) = z
    rw [← resetPairRank, resetOrdinary_eq_left F E h, E.first]
    change (pairWith (swapLegs E) g).adjoint (E.pair (⟪g,g⟫_ℂ • g) z) = z
    rw [hi, one_smul, resetPairSlice, hi, one_smul]
  let U : Unitary K L := LinearIsometryEquiv.ofSurjective V hV
  refine ⟨U, fun a y => ?_⟩
  change E.pair a (T y) = F.pair a y
  have h₁ := DFunLike.congr_fun (resetOrdinary_eq_left F E h
      (InnerProductSpace.rankOne ℂ a g)) (F.pair g y)
  have hy : E.pair g (T y) = F.pair g y := hp y
  rw [F.first, ← hy] at h₁
  change F.pair (⟪g,g⟫_ℂ • a) y =
    E.left.pull (InnerProductSpace.rankOne ℂ a g) (E.pair g (T y)) at h₁
  rw [E.first] at h₁
  change F.pair (⟪g,g⟫_ℂ • a) y = E.pair (⟪g,g⟫_ℂ • a) (T y) at h₁
  simpa only [hi, one_smul] using h₁.symm

open private coordinateVacuum_spec from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private coordinateAction from QG.Scalar.Laboratory.Paths.PathMemoryComplete

/-- Regroup a larger ordinary prefix using any already selected ordinary
head and preserve its spectator vacuum, with no new choice of head chart. -/
theorem resetOrdinary_nestedFixed {H K L : Hilbert} (S : Sectors H) (b : WhiteBasis)
    {m k : ℕ} (F : Split (oscillatorSpace m) K H)
    (G : Split (oscillatorSpace (m+k)) L H) (v : K.E) (w : L.E)
    (hFv : F.pair (coordinateVacuum m) v = S.vac)
    (hGv : G.pair (coordinateVacuum (m+k)) w = S.vac)
    (hF : ∀ z : PhaseSpace m, F.left.pull
      (unitaryOp (H := oscillatorSpace m) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (hG : ∀ z : PhaseSpace (m+k), G.left.pull
      (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z))) :
    ∃ (U : Hilbert) (C : Split (oscillatorSpace m) (oscillatorSpace k) (oscillatorSpace (m+k)))
      (B : Split (oscillatorSpace k) L U) (V : Unitary K U),
      (∀ a s y, F.pair a (V.symm (B.pair s y)) = G.pair (C.pair a s) y) ∧
      V v = B.pair (coordinateVacuum k) w ∧
      (∀ q p u v, C.left.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace k) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 (joinCoord q u) (joinCoord p v))) := by
  obtain ⟨U,C,B,E,hE,hEv,hEW,hCW⟩ := resetOrdinary_nested S b m k G w hGv hG
  have hFE (q p : Coord m) : F.left.pull
      (unitaryOp (H := oscillatorSpace m) (weylCoord 1 q p)) = E.left.pull
      (unitaryOp (H := oscillatorSpace m) (weylCoord 1 q p)) :=
    (hF (WithLp.toLp 2 (q,p))).trans (hEW (WithLp.toLp 2 (q,p))).symm
  let g := coordinateVacuum m
  have hg : ‖g‖ = 1 := by
    have hz := (coordinateVacuum_spec m).1 0
    rw [(coordinateAction m).zero, inner_self_eq_norm_sq_to_K] at hz
    have hsq : ‖g‖ ^ 2 = 1 := by
      exact_mod_cast (by simpa [g, weightG] using hz : ((‖g‖ : ℝ) : ℂ) ^ 2 = 1)
    nlinarith [norm_nonneg g]
  obtain ⟨V,hV⟩ := resetOrdinary_spectator F E hFE g hg
  refine ⟨U,C,B,V,fun a s y => ?_,?_,hCW⟩
  · rw [← hV, V.apply_symm_apply, hE]
  · have hp : E.pair g (V v) = E.pair g (B.pair (coordinateVacuum k) w) :=
      (hV g v).trans (hFv.trans hEv.symm)
    apply sub_eq_zero.mp
    have hx : E.pair g (V v - B.pair (coordinateVacuum k) w) = 0 := by
      change pairWith (swapLegs E) g (V v - B.pair (coordinateVacuum k) w) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hp
    simpa [pairNorm,hg] using (norm_eq_zero.mpr hx : ‖E.pair g _‖ = 0)

end QG.Scalar.Laboratory
