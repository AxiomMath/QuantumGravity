
import QG.Scalar.Laboratory.Paths.PathLoadedFiniteNumber
import QG.Scalar.Laboratory.Resets.PathResetUniformCutEnergy

/-! A common capped number coefficient for the original reset head and every enlarged prefix. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Recognition Witness
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite
open private pathOrdinaryMomentum from QG.Scalar.Laboratory.Paths.PathLoadedFiniteNumber

variable {c : Constants} {l : Layout} {r L : ℝ}

/-- A scale-independent coefficient for the finite loaded first-number cap. -/
def pathResetCutNumberBound {m : ℕ} (R : Reset l r c) (b : WhiteBasis)
    (p : Osc 4) (t G N : ℝ) : ℝ :=
  let q := 1 + 36 * |t| * Real.sqrt N + 972 * t ^ 2 * N + ‖p - pathPacketVector R‖
  (4 + 1296 * t ^ 2 * N) * ((G + 1) * q) ^ 2 +
    ∑ i : Path, ∑ j : Fin m, (pathOrdinaryMomentum (c := c) (l := l) (r := r) b m i j) ^ 2

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Keep the already installed ordinary head, memory and spectator. The cap
bound holds eventually along the exact finite loaded circuits at every scale. -/
theorem pathResetLoadedSandwichFinite_uniformCutNumber
    {H K Y : Hilbert} {m : ℕ} (S : Sectors H) (b : WhiteBasis)
    (F : Split (oscillatorSpace m) K H) (v : K.E)
    (hv : F.pair (coordinateVacuum m) v = S.vac)
    (hF : ∀ z : PhaseSpace m, F.left.pull
      (unitaryOp (H := oscillatorSpace m) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (J : Split H pathMemory Y)
    (D : Split (oscillatorSpace m) pathMemory (oscillatorSpace (m+4)))
    (hDv : D.pair (coordinateVacuum m) (coordinateVacuum 4) = coordinateVacuum (m+4))
    (hDw : ∀ (q p : Coord m) (u v : Coord 4),
      D.left.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 q p)) *
        D.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (Q : Split (oscillatorSpace (m+4)) K Y)
    (hQ : ∀ a s u, Q.pair (D.pair a u) s = J.pair (F.pair a s) u)
    (hp : ∀ j : Paths.Slot, resetMomentum (amplitude c.hbar (legLoad l r j)) ∈
      Submodule.span ℝ (b '' Set.Iio m))
    (A : Shear c) (hL : 0 < L) (hL₁ : 1 ≤ L) (R : Reset l r c) (p : Osc 4)
    (hpGraph : Graph (numberOp one_pos (coordinateId 4) 1) (pathPacketVector R) p)
    (U : Unitary (oscillatorSpace (m+4)) (oscillatorSpace (m+4)))
    {G N : ℝ} (hG : 0 ≤ G) (hN : 0 ≤ N)
    (hU : ∀ {x w}, Graph (numberOp one_pos (coordinateId (m+4)) 1) x w →
      ∃ z, Graph (numberOp one_pos (coordinateId (m+4)) 1) (U x) z ∧ ‖z‖ ≤ G * ‖w‖)
    (hMass : ∀ n : ℕ,
      let B (i a d : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val a.val d.val
      cubicCoefficientSq B ≤ N) :
    let t := -1 / c.hbar
    let B₀ := pathResetCutNumberBound (m := m) R b p t G N
    0 ≤ B₀ ∧ ∀ (i : Path) (d : ℝ), 0 ≤ d → ∀ᶠ n in atTop,
      (ev (pathResetLoadedSandwichFinite l r S A hL b m J (pathLiftRotation Q U)
        (J.pair S.vac (pathPacketVector R)) i n)
        (J.left.pull ((S.fock c.hbar).number.bounded (cost d)))).re ≤ B₀ * L ^ 2 := by
  intro t B₀
  let M (i : Path) := ∑ j : Fin m, (pathOrdinaryMomentum (c := c) (l := l) (r := r) b m i j) ^ 2
  let q := 1 + 36 * |t| * Real.sqrt N + 972 * t ^ 2 * N + ‖p - pathPacketVector R‖
  let P₀ := (4 + 1296 * t ^ 2 * N) * ((G + 1) * q) ^ 2
  have hC : 0 ≤ P₀ := by dsimp [P₀]; positivity
  have hM (i : Path) : 0 ≤ M i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨add_nonneg hC (Finset.sum_nonneg fun i _ => hM i), fun i d hd => ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨K',F',v',_,hv',hF'⟩ := resetOrdinary_split S b (m+k)
  obtain ⟨P,hPv,hPw⟩ := joinWeyl_split_dims (m+k) 4
  obtain ⟨C,hCv,hCw⟩ := joinWeyl_split_dims (m+4) k
  obtain ⟨_,_,_,_,Q',_,_,hQ',_,hRotation⟩ :=
    pathReset_nestedOrdinaryCarrier S b F F' v v' hv hv' hF hF' J D hDv hDw P hPv hPw C hCv hCw Q hQ
  let U' := resetReindexedRotation C U
  have hRot : pathLiftRotation Q U = pathLiftRotation Q' U' := hRotation _
  rw [hRot]
  let B (i a d : Fin (m+k)) := resetMask (comovingResetCoeff A hL b) m i.val a.val d.val
  have hMass' : cubicCoefficientSq B ≤ N := hMass (m+k)
  obtain ⟨w₀, hw₀, hw₀Bound⟩ := pathResetFirstPhase_numberBound P hPv hPw R B
    (pathReset_mask_symmetric A hL b m (m+k)) (-t) hpGraph
  have hq₀ : ‖w₀‖ ≤ q := by
    refine hw₀Bound.trans ?_
    rw [abs_neg, neg_sq]
    exact add_le_add_left (add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMass') (by positivity)) 1)
      (mul_le_mul_of_nonneg_left hMass' (by positivity))) _
  have hGraph := resetReindexedRotation_graph C hCv hCw U hG hU hw₀
  obtain ⟨z, hz, hzBound, _⟩ := hGraph
  have hZ : ‖z‖ ≤ (G + 1) * q := hzBound.trans (mul_le_mul_of_nonneg_left hq₀ (by positivity))
  erw [pathResetFirstPhase_column P hPv hPw R B (-t)] at hz
  have hCap := pathResetLoadedSandwichFinite_numberGraph S b F' hF' v' hv' J P Q'
    hQ' hPv hPw hp A R hL U' i hd hz
  let x := U' (P.pair (coordinateCubicPhase B (-t)) (pathPacketVector R))
  have hX : ‖x‖ = 1 := by
    change ‖U' (P.pair (coordinateCubicPhase B (-t)) (pathPacketVector R))‖ = 1
    rw [U'.norm_map, pairNorm, pathPacketVector_norm, mul_one]
    rw [← coordinateCubicMultiplier_vacuum]
    exact ((coordinateCubicMultiplier B (-t)).norm_map (coordinateVacuum (m+k))).trans
      ((cBasis (m+k)).orthonormal.norm_eq_one 0)
  change _ ≤ (4 + 1296 * t ^ 2 * cubicCoefficientSq B) * ‖z‖ ^ 2 +
    L ^ 2 * M i * ‖x‖ ^ 2 at hCap
  rw [hX, one_pow, mul_one] at hCap
  refine hCap.trans ?_
  have hCoeff : 4 + 1296 * t ^ 2 * cubicCoefficientSq B ≤ 4 + 1296 * t ^ 2 * N :=
    add_le_add_right (mul_le_mul_of_nonneg_left hMass' (by positivity)) _
  have hP : (4 + 1296 * t ^ 2 * cubicCoefficientSq B) * ‖z‖ ^ 2 ≤ P₀ :=
    mul_le_mul hCoeff (pow_le_pow_left₀ (norm_nonneg _) hZ _) (sq_nonneg _) (by positivity)
  have hLsq : 1 ≤ L ^ 2 := by nlinarith only [hL₁, sq_nonneg (L - 1)]
  have hTotal : M i ≤ ∑ j : Path, M j :=
    Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i)
  calc
    _ ≤ P₀ + L ^ 2 * ∑ j : Path, M j :=
      add_le_add hP (mul_le_mul_of_nonneg_left hTotal (sq_nonneg _))
    _ ≤ P₀ * L ^ 2 + L ^ 2 * ∑ j : Path, M j :=
      add_le_add_left (le_mul_of_one_le_right hC hLsq) _
    _ = B₀ * L ^ 2 := by change _ = (P₀ + ∑ j : Path, M j) * L ^ 2; ring

end QG.Scalar.Laboratory
