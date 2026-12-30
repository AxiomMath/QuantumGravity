
import QG.Scalar.Laboratory.Resets.ResetJoinedGraphEnergy
import QG.Scalar.Laboratory.Resets.CylinderNumberTransport

/-! Number-cap transport through the actual joined vacuum cylinder. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Oscillator Approximation Recognition Witness Spectral
open private ordinarySpectrum cylinderNumber_graph from QG.Scalar.Laboratory.Resets.CylinderNumberTransport
open private resetOrdinary_vacuumEmbedding resetCost_le_form resetFieldRead_columns
  from QG.Scalar.Laboratory.Resets.ResetOrdinaryEnergy
open private coordL2 coordinateId numberAction numberAction_graph from QG.Scalar.Laboratory.Resets.ResetNumber
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private numberAction_form schwartzLower from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private joinedColumns_inner from QG.Scalar.Laboratory.Resets.JoinedSchwartzEnergy
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite
open private cylinderVacuumEmbedding from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding

private theorem ordinary_lowering_sum {n : ℕ} (f : SchwartzMap (Coord n) ℂ) :
    (∑ i, ‖normalizedLower i f‖ ^ 2) = Complex.re ⟪coordL2 f, coordL2 (numberAction f)⟫_ℂ := by
  rw [numberAction_form]
  have hs : ‖(scale 1 : ℂ)‖ ^ 2 = 1/2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (scale_pos one_pos).le, scale, Real.sq_sqrt (by positivity)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(scale 1 : ℂ) • (show (oscillatorSpace n).E from coordL2 (schwartzLower i f))‖ ^ 2 = _
  rw [norm_smul, mul_pow, hs]
  rfl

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

include hF hv in
private theorem resetOrdinary_numberCap (hbar : ℝ)
    (f : SchwartzMap (Coord n) ℂ) {d : ℝ} (hd : 0 ≤ d) :
    (ev (F.pair (coordL2 f) v) ((S.fock hbar).number.bounded (cost d))).re ≤
      ∑ i, ‖normalizedLower i f‖ ^ 2 := by
  rw [resetOrdinary_vacuumEmbedding S b F hF v hv (show (oscillatorSpace n).E from coordL2 f),
    ordinary_lowering_sum]
  let N := ordinarySpectrum n
  let u : (oscillatorSpace n).E := coordL2 f
  let w : (oscillatorSpace n).E := coordL2 (numberAction f)
  let V := cylinderVacuumEmbedding S b n
  have hN : N.nonnegative := number_nonnegative _ _
  have hG : Graph N.operator u w := numberAction_graph f
  obtain ⟨z, hz, _⟩ := (rootSquare hN u w).mp hG
  have hf : N.form u u ⟪z,z⟫_ℂ := ⟨z,z,hz,hz,rfl⟩
  have hval := (formOperatorPair hN hz.choose hG).mp hf
  have ha : (S.fock hbar).number.nonnegative := by
    apply ContinuousLinearMap.ext
    intro a
    apply S.ext
    intro k
    have hk := (S.fock hbar).count (Set.Iio 0) measurableSet_Iio k a
    have hz : S.wave k (0 : H.E) =ᵐ[volume] 0 := by simpa using S.wave_smul k (0 : ℂ) a
    filter_upwards [hk, hz] with q hq hz
    change S.wave k ((S.fock hbar).number.P (Set.Iio 0) a) q = S.wave k 0 q
    change S.wave k ((S.fock hbar).number.P (Set.Iio 0) a) q =
      (if (k : ℝ) ∈ Set.Iio 0 then S.wave k a q else 0) at hq
    rw [hq, hz]
    simp [not_lt.mpr (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
  have he : (S.fock hbar).number.form (V u) (V u) ⟪z,z⟫_ℂ :=
    ⟨V z,V z,cylinderNumber_graph S b hbar radMeas hz,cylinderNumber_graph S b hbar radMeas hz,
      V.inner_map_map z z⟩
  exact (resetCost_le_form ha he hd).trans_eq (congrArg Complex.re hval.symm)

include hF hv hQ in
private theorem joinedHermiteNumber_cap
    (hC : ∀ a b, C.pair (cBasis n a) (cBasis m b) = cBasis (n+m) (joinOccupation a b))
    (hbar : ℝ) (p : CorePoly (n+m)) {d : ℝ} (hd : 0 ≤ d) :
    (ev (Q.pair (coordL2 (schwartzRealize one_pos p)) v)
      (J.left.pull ((S.fock hbar).number.bounded (cost d)))).re ≤
      ∑ i : Fin n, ‖normalizedLower (Fin.castAdd m i) (schwartzRealize one_pos p)‖ ^ 2 := by
  obtain ⟨s, r, hr, hl⟩ := joinedHermite_columns C hC p
  let f (j : s) := schwartzRealize one_pos (r j)
  let w (j : s) := cBasis m j
  have hw : Orthonormal ℂ w := (cBasis m).orthonormal.comp Subtype.val Subtype.val_injective
  have hx : Q.pair (coordL2 (schwartzRealize one_pos p)) v =
      ∑ j : s, J.pair (F.pair (coordL2 (f j)) v) (w j) := by
    calc
      _ = pairWith Q v (∑ j : s, C.pair (coordL2 (f j)) (w j)) := congrArg (pairWith Q v) hr
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => hQ _ _ _
  have hn (i : Fin n) :
      ‖normalizedLower (Fin.castAdd m i) (schwartzRealize one_pos p)‖ ^ 2 =
        ∑ j : s, ‖normalizedLower i (f j)‖ ^ 2 := by
    rw [hl i]
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change Complex.re ⟪∑ j : s, C.pair (normalizedLower i (f j)) (w j),
      ∑ j : s, C.pair (normalizedLower i (f j)) (w j)⟫_ℂ = _
    rw [joinedColumns_inner C w hw, Complex.re_sum]
    rfl
  rw [hx, resetFieldRead_columns J _ w hw, Complex.re_sum]
  simp_rw [hn]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => resetOrdinary_numberCap S b F hF v hv hbar (f j) hd

include hF hv hQ in
/-- Each capped physical Fock number read on the joined prefix is bounded
by the field lowering norms alone, with the original spectator retained. -/
theorem resetOrdinary_joinedSchwartzNumberCap
    (hV : C.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n+m))
    (hW : ∀ q p : Coord n, ∀ u v : Coord m,
      C.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n+m)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hbar : ℝ) (f : SchwartzMap (Coord (n+m)) ℂ) {d : ℝ} (hd : 0 ≤ d) :
    (ev (Q.pair (coordL2 f) v) (J.left.pull ((S.fock hbar).number.bounded (cost d)))).re ≤
      ∑ i : Fin n, ‖normalizedLower (Fin.castAdd m i) f‖ ^ 2 := by
  obtain ⟨p, hp, hl⟩ := coordinateSchwartz_lowering_approx f
  let Z := J.left.pull ((S.fock hbar).number.bounded (cost d))
  let T := pairWith Q v
  have hz := (T.continuous.tendsto _).comp hp
  have hRead := (Complex.continuous_re.tendsto _).comp
    (hz.inner (𝕜 := ℂ) ((Z.continuous.tendsto _).comp hz))
  have hBound := tendsto_finsetSum Finset.univ fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    (hl (Fin.castAdd m i)).norm.pow 2
  exact le_of_tendsto_of_tendsto hRead hBound (Eventually.of_forall fun j =>
    joinedHermiteNumber_cap S b F hF v hv J C Q hQ (joinedHermite_pair C hV hW) hbar (p j) hd)

end QG.Scalar.Laboratory
