import QG.Scalar.Laboratory.Resets.JoinedSchwartzEnergy
import QG.Scalar.Laboratory.Resets.JoinedCubicEnergy
import QG.Scalar.Laboratory.Resets.CoordinateGraphLower

/-! Actual bounded energy reads of the second cubic on the full number graph. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Witness Boson Recognition
open private coordL2 coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

/-- The physical joined Gram evaluated on the output of the maximal
first shifted number graph of the input column. -/
def resetJoinedGraphEnergy {n m : ℕ} (G : Fin n → Fin n → ℂ) (w : (oscillatorSpace (n+m)).E) : ℝ :=
  (∑ i, ∑ j, G i j *
    ⟪coordinateGraphLower (Fin.castAdd m i) w, coordinateGraphLower (Fin.castAdd m j) w⟫_ℂ).re

theorem resetJoinedGraphEnergy_continuous {n m : ℕ} (G : Fin n → Fin n → ℂ) :
    Continuous (fun w : (oscillatorSpace (n+m)).E => resetJoinedGraphEnergy G w) :=
  Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul
      ((coordinateGraphLower (Fin.castAdd m i)).continuous.inner (𝕜 := ℂ)
        (coordinateGraphLower (Fin.castAdd m j)).continuous))

/-- Uniform in the spectral test truncation, the actual padded cubic
changes the joined physical energy by the same quadratic kernel budget on
the full first number graph. Approximation is in that graph, so no
pointwise coordinate representative of the reached column is required. -/
theorem resetOrdinary_cubicEnergy_of_graph {H K Y : Hilbert} {n m d : ℕ}
    (S : Sectors H) (b : WhiteBasis) (F : Split (oscillatorSpace n) K H)
    (hF : ∀ z : PhaseSpace n, F.left.pull
      (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (v : K.E) (hv : F.pair (coordinateVacuum n) v = S.vac) (hvNorm : ‖v‖ = 1)
    (J : Split H (oscillatorSpace m) Y)
    (C : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n+m)))
    (Q : Split (oscillatorSpace (n+m)) K Y)
    (hQ : ∀ a k u, Q.pair (C.pair a u) k = J.pair (F.pair a k) u)
    (hV : C.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n+m))
    (hW : ∀ q p : Coord n, ∀ u v : Coord m,
      C.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n+m)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    {hbar : ℝ} (hh : 0 ≤ hbar) (ha : (S.fock hbar).energy.nonnegative)
    (he : ∀ i : Fin n, MemLp (energyMode b hbar i) 2 (Removal.dm 1))
    (A : Fin d → Fin n → ℂ)
    (hA : ∀ i j, cylinderEnergyGram b hbar i j = ∑ k, star (A k i) * A k j)
    (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    {x w : (oscillatorSpace (n+m)).E}
    (hw : Graph (numberOp one_pos (coordinateId (n+m)) 1) x w) {e : ℝ} (he₀ : 0 ≤ e) :
    let G := cylinderEnergyGram (n := n) b hbar
    let mass := (∑ i, ∑ j, G i j *
      ((18 * t ^ 2 * ∑ a : Fin n, ∑ k : Fin n, B i a k * B j a k : ℝ) : ℂ)).re
    let y := Q.pair (coordinateCubicMultiplier (padCoordinateCubic m B) t x) v
    (ev y (J.left.pull ((S.fock hbar).energy.bounded (cost e)))).re ≤
      2 * resetJoinedGraphEnergy G w + 36 * mass * ‖w‖ ^ 2 := by
  intro G mass y
  let U : Unitary (oscillatorSpace (n+m)) (oscillatorSpace (n+m)) :=
    coordinateCubicMultiplier (padCoordinateCubic m B) t
  let T := pairWith Q v
  let Z := J.left.pull ((S.fock hbar).energy.bounded (cost e))
  have hgram (i j : Fin n) (g : SchwartzMap (Coord (n+m)) ℂ) :
      ⟪Q.pair (Complex.I • normalizedLower (Fin.castAdd m i) g) v,
        Q.pair (Complex.I • normalizedLower (Fin.castAdd m j) g) v⟫_ℂ =
      ⟪normalizedLower (Fin.castAdd m i) g, normalizedLower (Fin.castAdd m j) g⟫_ℂ := by
    rw [Q.inner, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hvNorm]
    simp only [map_one, one_pow, mul_one, Complex.conj_I]
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hf (f : SchwartzMap (Coord (n+m)) ℂ) {w₀ : (oscillatorSpace (n+m)).E}
      (hw₀ : Graph (numberOp one_pos (coordinateId (n+m)) 1) (coordL2 f) w₀) :
      (ev (T (U (coordL2 f))) Z).re ≤
        2 * resetJoinedGraphEnergy G w₀ + 36 * mass * ‖w₀‖ ^ 2 := by
    let g := cubicPhaseSchwartz (padCoordinateCubic m B) t f
    have hg : (show (oscillatorSpace (n+m)).E from coordL2 g) = U (coordL2 f) :=
      cubicPhaseSchwartz_toLp _ _ _
    rw [← hg]
    have h := resetOrdinary_joinedSchwartzEnergy S b F hF v hv J C Q hQ hV hW hh ha he g he₀
    dsimp only at h
    simp_rw [hgram] at h
    refine h.trans ?_
    have hc := joinedCubicEnergy_bound G A hA B hB t f hw₀
    dsimp only at hc
    unfold resetJoinedGraphEnergy
    simp_rw [coordinateGraphLower_eq_schwartz _ f hw₀]
    exact hc
  obtain ⟨a,haCore,ht⟩ := mem_closure_iff_seq_limit.mp ((numberOp_core one_pos (coordinateId (n+m)) 1 _ _).mp hw)
  choose p hp using fun j => Set.mem_range.mp (haCore j)
  have ht' := ht.congr fun j => (hp j).symm
  let f (j : ℕ) := schwartzRealize one_pos (p j)
  let wj (j : ℕ) := core one_pos (coordinateId (n+m)) (weight one_pos (coordinateId (n+m)) (powerWeight 1) (p j))
  have hx : Tendsto (fun j => (show (oscillatorSpace (n+m)).E from coordL2 (f j))) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp ht'
  have hwj : Tendsto wj atTop (𝓝 w) := (continuous_snd.tendsto _).comp ht'
  have hy := (T.continuous.tendsto (U x)).comp ((U.continuous.tendsto x).comp hx)
  have hRead : Tendsto (fun j => (ev (T (U (coordL2 (f j)))) Z).re) atTop (𝓝 ((ev y Z).re)) :=
    (Complex.continuous_re.tendsto _).comp (hy.inner (𝕜 := ℂ) ((Z.continuous.tendsto _).comp hy))
  have hBound := (((resetJoinedGraphEnergy_continuous (m := m) G).tendsto w).comp hwj).const_mul 2
  have hNorm := (hwj.norm.pow 2).const_mul (36 * mass)
  exact le_of_tendsto_of_tendsto hRead (hBound.add hNorm) (Eventually.of_forall fun j =>
    hf (f j) (numberOp_poly one_pos (coordinateId (n+m)) 1 (p j)))

end QG.Scalar.Laboratory
