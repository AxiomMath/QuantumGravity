import QG.Scalar.Laboratory.Resets.JoinedHermiteColumns
import QG.Scalar.Laboratory.Resets.SchwartzHermiteLowerLimit
import QG.Scalar.Laboratory.Resets.ResetOrdinaryEnergy

/-! The physical weighted energy bound on arbitrary joined Schwartz vectors. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Approximation Witness Boson Recognition
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

private theorem joinedColumns_inner {H M Y : Hilbert} (J : Split H M Y)
    {ι : Type*} [Fintype ι] (w : ι → M.E) (hw : Orthonormal ℂ w) (u v : ι → H.E) :
    ⟪∑ j, J.pair (u j) (w j), ∑ j, J.pair (v j) (w j)⟫_ℂ = ∑ j, ⟪u j,v j⟫_ℂ := by
  classical
  simp only [sum_inner, inner_sum, J.inner, orthonormal_iff_ite.mp hw, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {H K Y : Hilbert} {n m : ℕ} (S : Sectors H) (b : WhiteBasis)
variable (F : Split (oscillatorSpace n) K H)
  (hF : ∀ z : PhaseSpace n, F.left.pull
    (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
      unitaryOp (S.displacement (resetPlaneAmplitude b z)))
  (v : K.E) (hv : F.pair (coordinateVacuum n) v = S.vac)
  (J : Split H (oscillatorSpace m) Y)
  (C : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n+m)))
  (Q : Split (oscillatorSpace (n+m)) K Y)
  (hQ : ∀ a k u, Q.pair (C.pair a u) k = J.pair (F.pair a k) u)

include hF hv hQ in
private theorem joinedHermite_energy
    (hC : ∀ a b, C.pair (cBasis n a) (cBasis m b) = cBasis (n+m) (joinOccupation a b))
    {hbar : ℝ} (hh : 0 ≤ hbar) (ha : (S.fock hbar).energy.nonnegative)
    (he : ∀ i : Fin n, MemLp (energyMode b hbar i) 2 (Removal.dm 1))
    (p : CorePoly (n+m)) {d : ℝ} (hd : 0 ≤ d) :
    let f := schwartzRealize one_pos p
    let x := Q.pair (coordL2 f) v
    let u (i : Fin n) := Q.pair (Complex.I • normalizedLower (Fin.castAdd m i) f) v
    (ev x (J.left.pull ((S.fock hbar).energy.bounded (cost d)))).re ≤
      (∑ i, ∑ k, cylinderEnergyGram b hbar i k * ⟪u i, u k⟫_ℂ).re := by
  dsimp only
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
  let u (i : Fin n) (j : s) := F.pair (Complex.I • normalizedLower i (f j)) v
  have hu (i : Fin n) : Q.pair (Complex.I • normalizedLower (Fin.castAdd m i) (schwartzRealize one_pos p)) v =
      ∑ j : s, J.pair (u i j) (w j) := by
    change pairWith Q v (Complex.I • normalizedLower (Fin.castAdd m i) (schwartzRealize one_pos p)) = _
    rw [hl i, Finset.smul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hc := (pairWith C (w j)).map_smul Complex.I (normalizedLower i (f j))
    change C.pair (Complex.I • normalizedLower i (f j)) (w j) =
      Complex.I • C.pair (normalizedLower i (f j)) (w j) at hc
    change Q.pair (Complex.I • C.pair (normalizedLower i (f j)) (w j)) v = _
    rw [← hc, hQ]
  have hgram : (∑ i : Fin n, ∑ k : Fin n, cylinderEnergyGram b hbar i k *
      ⟪∑ j : s, J.pair (u i j) (w j), ∑ j : s, J.pair (u k j) (w j)⟫_ℂ) =
        ∑ j : s, ∑ i : Fin n, ∑ k : Fin n, cylinderEnergyGram b hbar i k * ⟪u i j,u k j⟫_ℂ := by
    simp only [joinedColumns_inner J w hw, Finset.mul_sum]
    calc
      _ = ∑ i : Fin n, ∑ j : s, ∑ k : Fin n, cylinderEnergyGram b hbar i k * ⟪u i j,u k j⟫_ℂ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hx]
  simp only [hu]
  rw [hgram, Complex.re_sum]
  exact resetOrdinary_jointEnergy S b F hF v hv J hh ha he f w hw hd

include hF hv hQ in
/-- Every joined Schwartz vector, with the original spectator unchanged,
has its truncated physical field mean bounded by the actual Gram of its
normalized field derivatives in the joined coordinates. -/
theorem resetOrdinary_joinedSchwartzEnergy
    (hV : C.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n+m))
    (hW : ∀ q p : Coord n, ∀ u v : Coord m,
      C.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n+m)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    {hbar : ℝ} (hh : 0 ≤ hbar) (ha : (S.fock hbar).energy.nonnegative)
    (he : ∀ i : Fin n, MemLp (energyMode b hbar i) 2 (Removal.dm 1))
    (f : SchwartzMap (Coord (n+m)) ℂ) {d : ℝ} (hd : 0 ≤ d) :
    let x := Q.pair (coordL2 f) v
    let u (i : Fin n) := Q.pair (Complex.I • normalizedLower (Fin.castAdd m i) f) v
    (ev x (J.left.pull ((S.fock hbar).energy.bounded (cost d)))).re ≤
      (∑ i, ∑ k, cylinderEnergyGram b hbar i k * ⟪u i, u k⟫_ℂ).re := by
  dsimp only
  obtain ⟨p, hp, hl⟩ := coordinateSchwartz_lowering_approx f
  let L := pairWith Q v
  let A := J.left.pull ((S.fock hbar).energy.bounded (cost d))
  let z (j : ℕ) := L (coordL2 (schwartzRealize one_pos (p j)))
  let z₀ := L (coordL2 f)
  let U (j : ℕ) (i : Fin n) := L (Complex.I • normalizedLower (Fin.castAdd m i) (schwartzRealize one_pos (p j)))
  let U₀ (i : Fin n) := L (Complex.I • normalizedLower (Fin.castAdd m i) f)
  have hz : Tendsto z atTop (𝓝 z₀) := (L.continuous.tendsto _).comp hp
  have hx : Tendsto (fun j => (ev (z j) A).re) atTop (𝓝 ((ev z₀ A).re)) :=
    (Complex.continuous_re.tendsto _).comp (hz.inner (𝕜 := ℂ) ((A.continuous.tendsto _).comp hz))
  have hu (i : Fin n) : Tendsto (fun j => U j i) atTop (𝓝 (U₀ i)) :=
    (L.continuous.tendsto _).comp ((hl (Fin.castAdd m i)).const_smul Complex.I)
  have hg : Tendsto (fun j => (∑ i, ∑ k, cylinderEnergyGram b hbar i k * ⟪U j i, U j k⟫_ℂ).re)
      atTop (𝓝 ((∑ i, ∑ k, cylinderEnergyGram b hbar i k * ⟪U₀ i,U₀ k⟫_ℂ).re)) :=
    (Complex.continuous_re.tendsto _).comp
      (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun k _ =>
        ((hu i).inner (𝕜 := ℂ) (hu k)).const_mul (cylinderEnergyGram b hbar i k))
  exact le_of_tendsto_of_tendsto hx hg (Eventually.of_forall fun j =>
    joinedHermite_energy S b F hF v hv J C Q hQ (joinedHermite_pair C hV hW) hh ha he (p j) hd)

end QG.Scalar.Laboratory
