
import QG.Scalar.Laboratory.Paths.PathJoinedNumberCap
import QG.Scalar.Laboratory.Paths.PathMomentumWeyl
import QG.Scalar.Laboratory.Resets.PhaseVacuumNumberBound

/-! Capped first number of the final cubic and momentum displacement on a joined graph. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel Boson Oscillator Approximation Recognition Witness Spectral
open private coordinateId coordL2 numberAction from QG.Scalar.Laboratory.Resets.ResetNumber
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private ordinary_lowering_sum from QG.Scalar.Laboratory.Paths.PathJoinedNumberCap

private theorem fieldLower_sum_bound {n m : ℕ} (f : SchwartzMap (Coord (n+m)) ℂ)
    {w : (oscillatorSpace (n+m)).E}
    (hw : Graph (numberOp one_pos (coordinateId (n+m)) 1) (coordL2 f) w) :
    (∑ i : Fin n, ‖normalizedLower (Fin.castAdd m i) f‖ ^ 2) ≤ ‖w‖ ^ 2 := by
  have h1 : (∑ i : Fin n, ‖normalizedLower (Fin.castAdd m i) f‖ ^ 2) ≤
      ∑ i : Fin (n+m), ‖normalizedLower i f‖ ^ 2 := by
    rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply h1.trans
  let u : (oscillatorSpace (n+m)).E := coordL2 f
  let v : (oscillatorSpace (n+m)).E := coordL2 (numberAction f)
  have hw' : w = u + v := graphUnique hw (coordinateSchwartz_numberGraph f)
  have hN : (∑ i : Fin (n+m), ‖normalizedLower i f‖ ^ 2) = Complex.re ⟪u,v⟫_ℂ :=
    ordinary_lowering_sum f
  have h : (⟪u,w⟫_ℂ).re ≤ ‖u‖ * ‖w‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [hw', inner_add_right, Complex.add_re, ← hN,
    ← show ‖u‖ ^ 2 = (⟪u,u⟫_ℂ).re from norm_sq_eq_re_inner (𝕜 := ℂ) u] at h
  have hwSum : ‖u‖ * ‖u + v‖ ≤ ‖u‖ ^ 2 + ‖u + v‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖u‖ - ‖u + v‖), sq_nonneg ‖u‖, sq_nonneg ‖u + v‖]
  rw [hw']
  linarith only [h, hwSum]

private theorem loadedPhase_fieldLower_bound {n m : ℕ} (B : CoordinateCubic n)
    (hB : CubicSymmetric B) (t : ℝ) (p : Coord (n+m))
    (f : SchwartzMap (Coord (n+m)) ℂ) {w : (oscillatorSpace (n+m)).E}
    (hw : Graph (numberOp one_pos (coordinateId (n+m)) 1) (coordL2 f) w) :
    let g := momentumWeylSchwartz p (cubicPhaseSchwartz (padCoordinateCubic m B) t f)
    (∑ i : Fin n, ‖normalizedLower (Fin.castAdd m i) g‖ ^ 2) ≤
      (4 + 1296 * t ^ 2 * cubicCoefficientSq B) * ‖w‖ ^ 2 +
      (∑ i : Fin n, (p (Fin.castAdd m i)) ^ 2) * ‖(show (oscillatorSpace (n+m)).E from coordL2 f)‖ ^ 2 := by
  intro g
  let G (i j : Fin n) : ℂ := if i = j then 1 else 0
  have hG (i j : Fin n) : G i j = ∑ k : Fin n, star (G k i) * G k j := by
    simp only [G, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let f' := cubicPhaseSchwartz (padCoordinateCubic m B) t f
  have hC : (∑ i : Fin n, ‖normalizedLower (Fin.castAdd m i) f'‖ ^ 2) ≤
      2 * ‖w‖ ^ 2 + 36 * (18 * t ^ 2 * cubicCoefficientSq B) * ‖w‖ ^ 2 := by
    have he (u : SchwartzMap (Coord (n+m)) ℂ) :
        (∑ i : Fin n, ∑ j : Fin n, G i j *
          ⟪normalizedLower (Fin.castAdd m i) u, normalizedLower (Fin.castAdd m j) u⟫_ℂ).re =
          ∑ i : Fin n, ‖normalizedLower (Fin.castAdd m i) u‖ ^ 2 := by
      simp only [G, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.re_sum,
        ← show ∀ z : (oscillatorSpace (n+m)).E, ‖z‖ ^ 2 = (⟪z,z⟫_ℂ).re from fun z => norm_sq_eq_re_inner (𝕜 := ℂ) z]
    have hmass :
        (∑ i : Fin n, ∑ j : Fin n, G i j *
          ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n, B i a d * B j a d : ℝ) : ℂ)).re =
          18 * t ^ 2 * cubicCoefficientSq B := by
      simp only [G, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Complex.re_sum, Complex.ofReal_re, ← pow_two, ← Finset.mul_sum, cubicCoefficientSq_eq]
    have hc := joinedCubicEnergy_bound G G hG B hB t f hw
    dsimp only at hc
    rw [he, he, hmass] at hc
    have hb := mul_le_mul_of_nonneg_left (fieldLower_sum_bound (n := n) (m := m) f hw)
      (show (0 : ℝ) ≤ 2 by norm_num)
    exact hc.trans (add_le_add_left hb _)
  let u : (oscillatorSpace (n+m)).E := coordL2 f
  have hPhase : (show (oscillatorSpace (n+m)).E from coordL2 f') =
      coordinateCubicMultiplier (padCoordinateCubic m B) t u := cubicPhaseSchwartz_toLp _ _ _
  have hs : (scale 1) ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hp (i : Fin n) :
      ‖normalizedLower (Fin.castAdd m i) g‖ ^ 2 ≤
        2 * ‖normalizedLower (Fin.castAdd m i) f'‖ ^ 2 + (p (Fin.castAdd m i)) ^ 2 * ‖u‖ ^ 2 := by
    let j := Fin.castAdd m i
    let W : Unitary (oscillatorSpace (n+m)) (oscillatorSpace (n+m)) := weylCoord 1 0 p
    let a := W (normalizedLower j f')
    let b := ((scale 1 : ℂ) * Complex.I * (p j : ℂ)) • W (coordL2 f')
    have h₁ : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
      nlinarith only [h, sq_nonneg (‖a‖ - ‖b‖)]
    have ha : ‖a‖ = ‖normalizedLower j f'‖ := W.norm_map _
    have hb : ‖b‖ ^ 2 = (1/2 : ℝ) * (p j) ^ 2 * ‖u‖ ^ 2 := by
      change ‖((scale 1 : ℂ) * Complex.I * (p j : ℂ)) • W (coordL2 f')‖ ^ 2 = _
      have hW : ‖W (show (oscillatorSpace (n+m)).E from coordL2 f')‖ = ‖u‖ :=
        (W.norm_map _).trans ((congrArg norm hPhase).trans ((coordinateCubicMultiplier (padCoordinateCubic m B) t).norm_map _))
      rw [norm_smul, hW]
      simp only [norm_mul, Complex.norm_I, mul_one, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs]
    change ‖normalizedLower j (momentumWeylSchwartz p f')‖ ^ 2 ≤ _
    rw [momentumWeylSchwartz_lower]
    change ‖a + b‖ ^ 2 ≤ _
    rw [ha, hb] at h₁
    linarith only [h₁]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  exact hsum.trans (by nlinarith only [hC])

variable {H K Y : Hilbert} {n m : ℕ} (S : Sectors H) (b : WhiteBasis)
  (F : Split (oscillatorSpace n) K H)
  (hF : ∀ z : PhaseSpace n, F.left.pull
    (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
      unitaryOp (S.displacement (resetPlaneAmplitude b z)))
  (v : K.E) (hv : F.pair (coordinateVacuum n) v = S.vac)
  (J : Split H (oscillatorSpace m) Y)
  (C : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n+m)))
  (Q : Split (oscillatorSpace (n+m)) K Y)
  (hQ : ∀ a k u, Q.pair (C.pair a u) k = J.pair (F.pair a k) u)

include hF hv hQ in
/-- The final phase and momentum displacement cost one first number form,
uniformly over all caps, with an additive quadratic momentum contribution. -/
theorem resetOrdinary_loadedNumberCap_of_graph
    (hV : C.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n+m))
    (hW : ∀ q p : Coord n, ∀ u v : Coord m,
      C.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n+m)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hbar : ℝ) (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ) (p : Coord (n+m))
    {x w : (oscillatorSpace (n+m)).E}
    (hw : Graph (numberOp one_pos (coordinateId (n+m)) 1) x w) {d : ℝ} (hd : 0 ≤ d) :
    let y := Q.pair (weylCoord 1 0 p (coordinateCubicMultiplier (padCoordinateCubic m B) t x)) v
    (ev y (J.left.pull ((S.fock hbar).number.bounded (cost d)))).re ≤
      (4 + 1296 * t ^ 2 * cubicCoefficientSq B) * ‖w‖ ^ 2 +
      (∑ i : Fin n, (p (Fin.castAdd m i)) ^ 2) * ‖x‖ ^ 2 := by
  intro y
  let T := pairWith Q v
  let Z := J.left.pull ((S.fock hbar).number.bounded (cost d))
  let V : Unitary (oscillatorSpace (n+m)) (oscillatorSpace (n+m)) :=
    (coordinateCubicMultiplier (padCoordinateCubic m B) t).trans (weylCoord 1 0 p)
  have hSchwartz (f : SchwartzMap (Coord (n+m)) ℂ) {w₀ : (oscillatorSpace (n+m)).E}
      (hw₀ : Graph (numberOp one_pos (coordinateId (n+m)) 1) (coordL2 f) w₀) :
      (ev (T (V (coordL2 f))) Z).re ≤ (4 + 1296 * t ^ 2 * cubicCoefficientSq B) * ‖w₀‖ ^ 2 +
        (∑ i : Fin n, (p (Fin.castAdd m i)) ^ 2) *
          ‖(show (oscillatorSpace (n+m)).E from coordL2 f)‖ ^ 2 := by
    let g := momentumWeylSchwartz p (cubicPhaseSchwartz (padCoordinateCubic m B) t f)
    have hg : (show (oscillatorSpace (n+m)).E from coordL2 g) = V (coordL2 f) := by
      change coordL2 (momentumWeylSchwartz p (cubicPhaseSchwartz (padCoordinateCubic m B) t f)) =
        weylCoord 1 0 p (coordinateCubicMultiplier (padCoordinateCubic m B) t (coordL2 f))
      rw [momentumWeylSchwartz_toLp]
      exact congrArg (weylCoord 1 0 p) (cubicPhaseSchwartz_toLp _ _ _)
    rw [← hg]
    exact (resetOrdinary_joinedSchwartzNumberCap S b F hF v hv J C Q hQ hV hW hbar g hd).trans
      (loadedPhase_fieldLower_bound B hB t p f hw₀)
  obtain ⟨a,haCore,ht⟩ := mem_closure_iff_seq_limit.mp ((numberOp_core one_pos (coordinateId (n+m)) 1 _ _).mp hw)
  choose q hq using fun j => Set.mem_range.mp (haCore j)
  have ht' := ht.congr fun j => (hq j).symm
  let f (j : ℕ) := schwartzRealize one_pos (q j)
  let wj (j : ℕ) := core one_pos (coordinateId (n+m)) (weight one_pos (coordinateId (n+m)) (powerWeight 1) (q j))
  have hx : Tendsto (fun j => (show (oscillatorSpace (n+m)).E from coordL2 (f j))) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp ht'
  have hwj : Tendsto wj atTop (𝓝 w) := (continuous_snd.tendsto _).comp ht'
  have hy := (T.continuous.tendsto (V x)).comp ((V.continuous.tendsto x).comp hx)
  have hRead : Tendsto (fun j => (ev (T (V (coordL2 (f j)))) Z).re) atTop (𝓝 ((ev y Z).re)) :=
    (Complex.continuous_re.tendsto _).comp (hy.inner (𝕜 := ℂ) ((Z.continuous.tendsto _).comp hy))
  have hBound := ((hwj.norm.pow 2).const_mul (4 + 1296 * t ^ 2 * cubicCoefficientSq B)).add
    ((hx.norm.pow 2).const_mul (∑ i : Fin n, (p (Fin.castAdd m i)) ^ 2))
  exact le_of_tendsto_of_tendsto hRead hBound (Eventually.of_forall fun j =>
    hSchwartz (f j) (numberOp_poly one_pos (coordinateId (n+m)) 1 (q j)))

end QG.Scalar.Laboratory
