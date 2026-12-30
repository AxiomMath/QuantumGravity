import QG.Scalar.Laboratory.Resets.ResetSelectedNumberGraph
import QG.Scalar.Laboratory.Resets.CoordinateGraphLower

/-! The amplified reset preserves the appended physical lowering rows on
the maximal first number graph. -/

noncomputable section

open scoped InnerProductSpace BigOperators

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness Spectral
open private cBasis joinStep_right from QG.Scalar.Laboratory.Resets.JoinedHermite
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private num from QG.Scalar.Laboratory.Resets.ResetHeadNumberGraph

variable {n m : ℕ}

section Amplified

variable (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
variable (hVac : J.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n + m))
variable (hWeyl : ∀ (q p : Coord n) (r s : Coord m),
  J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
    J.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 r s)) =
      unitaryOp (H := oscillatorSpace (n + m)) (weylCoord 1 (joinCoord q r) (joinCoord p s)))

set_option backward.isDefEq.respectTransparency false in
include hVac hWeyl in
private theorem appendedGraphLower_of_coeff
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n)) (j : Fin m)
    (L : (oscillatorSpace (n + m)).E → (oscillatorSpace (n + m)).E)
    (hCoeff : ∀ (a : Occupation (n + m)) {v w}, Graph (num (n + m)) v w →
      ⟪cBasis (n + m) a, L w⟫_ℂ = (Real.sqrt (a (Fin.natAdd n j) + 1 : ℝ) : ℂ) *
        ⟪cBasis (n + m) (a + step (Fin.natAdd n j)), v⟫_ℂ)
    {x w z} (hx : Graph (num (n + m)) x w)
    (hy : Graph (num (n + m)) (pathLiftRotation J U x) z) :
    L z = pathLiftRotation J U (L w) := by
  let V := pathLiftRotation J U
  let c (d : Occupation m) : ℂ := Real.sqrt (d j + 1 : ℝ)
  have hBasis := joinedHermite_pair J hVac hWeyl
  have hShift (u : (oscillatorSpace n).E) (d : Occupation m) {v a}
      (h : Graph (num (n + m)) v a) :
      ⟪J.pair u (cBasis m d), L a⟫_ℂ =
        c d * ⟪J.pair u (cBasis m (d + step j)), v⟫_ℂ := by
    let T := pairWith J (cBasis m d)
    let S := pairWith J (cBasis m (d + step j))
    have he : T.adjoint (L a) = c d • S.adjoint v := by
      apply eqByTotal (basisTotal (cBasis n))
      intro b
      rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right]
      change ⟪J.pair (cBasis n b) (cBasis m d), L a⟫_ℂ =
        c d * ⟪J.pair (cBasis n b) (cBasis m (d + step j)), v⟫_ℂ
      rw [hBasis, hBasis, hCoeff _ h, joinOccupation_right, joinStep_right]
    have heU := congrArg (fun a => ⟪u, a⟫_ℂ) he
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right] at heU
    exact heU
  have hInner (u : (oscillatorSpace n).E) (v : (oscillatorSpace m).E)
      (a : (oscillatorSpace (n + m)).E) :
      ⟪J.pair u v, V a⟫_ℂ = ⟪J.pair (U.symm u) v, a⟫_ℂ := by
    rw [← V.inner_map_map (J.pair (U.symm u) v) a]
    change ⟪J.pair u v, V a⟫_ℂ = ⟪pathLiftRotation J U (J.pair (U.symm u) v), V a⟫_ℂ
    rw [pathLiftRotation_pair, U.apply_symm_apply]
  apply eqByTotal (pair_total_of_total J (basisTotal (cBasis n)) (basisTotal (cBasis m)))
  rintro ⟨a, d⟩
  change ⟪J.pair (cBasis n a) (cBasis m d), L z⟫_ℂ =
    ⟪J.pair (cBasis n a) (cBasis m d), V (L w)⟫_ℂ
  rw [hShift _ _ hy, hInner, hInner, hShift _ _ hx]

include hVac hWeyl in
/-- Exact normalized lowering along any appended coordinate commutes
with the amplified head unitary on the maximal first number graph. -/
theorem resetAmplified_appendedGraphLower
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n)) (j : Fin m)
    {x w z} (hx : Graph (num (n + m)) x w)
    (hy : Graph (num (n + m)) (pathLiftRotation J U x) z) :
    coordinateGraphLower (Fin.natAdd n j) z =
      pathLiftRotation J U (coordinateGraphLower (Fin.natAdd n j) w) :=
  appendedGraphLower_of_coeff J hVac hWeyl U j (coordinateGraphLower (Fin.natAdd n j))
    (fun a {_ _} h => coordinateGraphLower_coeff (Fin.natAdd n j) a h) hx hy

private theorem graphLowerRow_sub_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) (hNorm : ∀ w, ‖L w‖ ≤ ‖w‖) (V : E ≃ₗᵢ[ℂ] E)
    (w z : E) {C : ℝ} (hz : ‖z‖ ≤ C * ‖w‖) :
    ‖L z - V (L w)‖ ≤ (C + 1) * ‖w‖ := by
  calc
    _ ≤ ‖L z‖ + ‖V (L w)‖ := norm_sub_le _ _
    _ ≤ C * ‖w‖ + ‖w‖ := add_le_add ((hNorm z).trans hz) ((V.norm_map _).le.trans (hNorm w))
    _ = _ := by rw [add_mul, one_mul]

include hVac hWeyl in
/-- An amplified reset keeps every spectator row and changes the
specified head field rows by a squared sum bounded solely by the input
graph norm, the head row count, and the amplified graph constant. -/
theorem resetAmplified_graphLowerRows
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n)) {k : ℕ} (r : Fin k ↪ Fin n)
    {x w z} (hx : Graph (num (n + m)) x w)
    (hy : Graph (num (n + m)) (pathLiftRotation J U x) z)
    {C : ℝ} (hz : ‖z‖ ≤ C * ‖w‖) :
    let d (i : Fin (n + m)) := coordinateGraphLower i z -
      pathLiftRotation J U (coordinateGraphLower i w)
    (∀ j : Fin m, d (Fin.natAdd n j) = 0) ∧
      (∑ i : Fin k, ‖d (Fin.castAdd m (r i))‖ ^ 2) ≤ (k : ℝ) * ((C + 1) * ‖w‖) ^ 2 := by
  intro d
  constructor
  · intro j
    exact sub_eq_zero.mpr (resetAmplified_appendedGraphLower J hVac hWeyl U j hx hy)
  · calc
      _ ≤ ∑ _ : Fin k, ((C + 1) * ‖w‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact graphLowerRow_sub_norm (coordinateGraphLower (Fin.castAdd m (r i)))
          (coordinateGraphLower_norm_le _) (pathLiftRotation J U) w z hz
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Amplified

/-- The selected reset gives a single bound on the changed physical
field rows at every angle and for any number of appended field modes.
The four memory slots lie between the fixed and appended field modes;
neither their rows nor the unchanged appended rows are charged here. -/
theorem resetSelected_graphLowerRows
    (J : Split (oscillatorSpace n) (oscillatorSpace 4) (oscillatorSpace (n + 4)))
    (hVac : J.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n + 4))
    (hWeyl : ∀ (q p : Coord n) (r s : Coord 4),
      J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        J.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 r s)) =
          unitaryOp (H := oscillatorSpace (n + 4)) (weylCoord 1 (joinCoord q r) (joinCoord p s)))
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n)) (i : Fin 4 ↪ Fin n)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : ∀ {x w}, Graph (num n) x w → ∃ y, Graph (num n) (U x) y ∧ ‖y‖ ≤ A * ‖w‖)
    (hUi : ∀ {x w}, Graph (num n) x w → ∃ y, Graph (num n) (U.symm x) y ∧ ‖y‖ ≤ B * ‖w‖)
    (C : Split (oscillatorSpace (n + 4)) (oscillatorSpace m) (oscillatorSpace (n + 4 + m)))
    (hCV : C.pair (coordinateVacuum (n + 4)) (coordinateVacuum m) = coordinateVacuum (n + 4 + m))
    (hCW : ∀ (q p : Coord (n + 4)) (r s : Coord m),
      C.left.pull (unitaryOp (H := oscillatorSpace (n + 4)) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 r s)) =
          unitaryOp (H := oscillatorSpace (n + 4 + m)) (weylCoord 1 (joinCoord q r) (joinCoord p s)))
    (θ : Fin 4 → ℝ) {x w} (hx : Graph (num (n + 4 + m)) x w) :
    let V := pathLiftRotation C (resetSelectedHead J U i θ)
    ∃ z, Graph (num (n + 4 + m)) (V x) z ∧
      ‖z‖ ≤ ((B + 1) * (A + 1) + 1) * ‖w‖ ∧
      let d (j : Fin (n + 4 + m)) := coordinateGraphLower j z - V (coordinateGraphLower j w)
      (∀ j : Fin m, d (Fin.natAdd (n + 4) j) = 0) ∧
        (∑ j : Fin n, ‖d (Fin.castAdd m (Fin.castAdd 4 j))‖ ^ 2) ≤
          (n : ℝ) * (((B + 1) * (A + 1) + 1 + 1) * ‖w‖) ^ 2 := by
  obtain ⟨z, hz, hzNorm⟩ := resetSelected_firstNumberGraph J hVac hWeyl U i hA hB hU hUi
    m C hCV hCW θ hx
  exact ⟨z, hz, hzNorm, resetAmplified_graphLowerRows C hCV hCW (resetSelectedHead J U i θ)
    (Fin.castAddEmb 4) hx hz hzNorm⟩

end QG.Scalar.Laboratory
