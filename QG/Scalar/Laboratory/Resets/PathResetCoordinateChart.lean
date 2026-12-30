import QG.Scalar.Laboratory.Resets.PathResetWeightedFrame
import QG.Scalar.Laboratory.Resets.ResetCoordinateChart
import QG.Scalar.Laboratory.Resets.ResetCoordinateFourier

/-! Restriction of the actual reset planes to their weighted white prefix. -/

noncomputable section

open Filter MeasureTheory Set Submodule
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Oscillator ContinuousLinearMap

private def resetPrefixAssemble (b : WhiteBasis) (n : ℕ) : Coord n →L[ℝ] realFrameSpace :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => assemble b (WithLp.ofLp u)
    map_add' := fun u v => assemble_add b (WithLp.ofLp u) (WithLp.ofLp v)
    map_smul' := by
      intro t u
      change (∑ i : Fin n, (t * u i) • b i.val) = t • ∑ i : Fin n, u i • b i.val
      simp only [mul_smul, Finset.smul_sum] }

private theorem resetPrefix_read (b : WhiteBasis) (n : ℕ) (u : realFrameSpace) :
    (resetPrefixAssemble b n).adjoint u = WithLp.toLp 2 (readout b n u) := by
  apply ext_inner_left ℝ
  intro v
  rw [(resetPrefixAssemble b n).adjoint_inner_right]
  change ⟪assemble b (WithLp.ofLp v),u⟫_ℝ = _
  rw [assemble_inner, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem resetPrefix_inner (b : WhiteBasis) (n : ℕ) {u v : realFrameSpace}
    (hu : u ∈ span ℝ (b '' Iio n)) :
    ⟪(resetPrefixAssemble b n).adjoint u, (resetPrefixAssemble b n).adjoint v⟫_ℝ =
      ⟪u,v⟫_ℝ := by
  rw [(resetPrefixAssemble b n).adjoint_inner_right, resetPrefix_read]
  change ⟪project b n u,v⟫_ℝ = _
  rw [(resetWhiteSpan_project b le_rfl hu).1]

open private reset_coordinate_comp_id reset_coordinate_comp_selfAdjoint
  from QG.Scalar.Laboratory.Resets.PathResetFrame

private theorem resetWeyl_sign {n : ℕ} (q p : Coord n) (v : Osc n) :
    weylCoord (-1) q p v = weylCoord 1 q (-p) v := by
  apply Lp.ext
  filter_upwards [weylCoord_apply (-1) q p v, weylCoord_apply 1 q (-p) v] with x h₁ h₂
  rw [h₁, h₂, inner_neg_left, div_one, div_neg, div_one]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical reset chart is the composition of an inverse quadratic
phase, a real configuration change, and the normalized Fourier exchange. -/
theorem pathReset_scaledCoordinateChart_factors {c : Constants} {l : Layout} {r : ℝ}
    (R : Reset l r c) (b : WhiteBasis) (n : ℕ) {s : ℝ} (hs : s ≠ 0)
    (hspan : ∀ i : Paths.Slot, let K := span ℝ (b '' Iio n)
      shift (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ K) :
    ∃ (e : Coord n ≃L[ℝ] Coord n) (M : Coord n →L[ℝ] Coord n) (i : Paths.Slot ↪ Fin n),
      M.adjoint = M ∧
      let V := ((Geometry.PriorGaussian.quadraticPhase (-1) M).symm.trans
        (Geometry.PriorGaussian.linearChange e)).trans
          (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
      ∀ (j : Paths.Slot) (t : ℝ) (v : Osc n),
        let f := amplitude c.hbar (R.q j)
        let g := amplitude c.hbar (legLoad l r j)
        let read := fun u => WithLp.toLp 2 (readout b n u)
        let d := t • (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
        V (weylCoord 1 (t • (s⁻¹ • read (shift f))) (-(t • (s • read (resetMomentum f)))) v) =
          weylCoord 1 0 d (V v) ∧
        V (weylCoord 1 0 (-(t • (s • read (resetMomentum g)))) v) = weylCoord 1 d 0 (V v) := by
  let S := (resetPrefixAssemble b n).adjoint
  let U := s⁻¹ • S.comp (pathResetTranslation R)
  let W := s • S.comp (pathResetDrift R)
  let P := s • S.comp (pathResetLeg (c := c) (l := l) (r := r))
  let a := EuclideanSpace.basisFun Paths.Slot ℝ
  have hU (i : Paths.Slot) : U (a i) = s⁻¹ • S (shift (amplitude c.hbar (R.q i))) := by
    change s⁻¹ • S (pathResetTranslation R (a i)) = _
    rw [pathResetTranslation_basis]
    rfl
  have hW (i : Paths.Slot) : W (a i) = s • S (resetMomentum (amplitude c.hbar (R.q i))) := by
    change s • S (pathResetDrift R (a i)) = _
    rw [pathResetDrift_basis]
    rfl
  have hP (i : Paths.Slot) : P (a i) = s • S (resetMomentum (amplitude c.hbar (legLoad l r i))) := by
    change s • S (pathResetLeg (c := c) (l := l) (r := r) (a i)) = _
    rw [pathResetLeg_basis]
    rfl
  have hp : P.adjoint.comp U = ContinuousLinearMap.id ℝ PathResetCoordinates := by
    apply reset_coordinate_comp_id
    intro i j
    rw [hP, hU, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hs,
      one_mul, resetPrefix_inner b n (hspan i).2.2]
    exact reset_slot_dual R i j
  have hinner₁ (x y : Coord n) : ⟪s⁻¹ • x, s • y⟫_ℝ = ⟪x,y⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hinner₂ (x y : Coord n) : ⟪s • x, s⁻¹ • y⟫_ℝ = ⟪x,y⟫_ℝ := by
    rw [real_inner_comm, hinner₁, real_inner_comm]
  have hsym : (U.adjoint.comp W).adjoint = U.adjoint.comp W := by
    apply reset_coordinate_comp_selfAdjoint
    intro i j
    rw [hU i, hW j, hW i, hU j, hinner₁, hinner₂, resetPrefix_inner b n (hspan i).1,
      resetPrefix_inner b n (hspan i).2.1]
    exact reset_slot_isotropic R i j
  obtain ⟨e, M, i, hM, hV⟩ := resetCoordinateChart_weyl_factors U W P hp hsym (-1)
  let E := resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨e, M, i, hM, fun j t v => ?_⟩
  have h := hV j t v
  dsimp only at h
  rw [map_smul U, map_smul W, map_smul P, hU, hW, hP] at h
  simp only [S, resetPrefix_read, resetWeyl_sign, neg_zero] at h
  dsimp only [LinearIsometryEquiv.trans_apply] at h ⊢
  rw [h.1, h.2]
  simp only [resetCoordinateExchange_weyl, neg_zero, neg_neg]
  exact ⟨trivial, trivial⟩

set_option backward.isDefEq.respectTransparency false in
/-- One normalized chart converts all reset and load axes on a common
prescribed prefix, including when the prefix is chosen for a weighted
graph bound. The two real white quadratures are rescaled reciprocally. -/
theorem pathReset_scaledCoordinateChart {c : Constants} {l : Layout} {r : ℝ}
    (R : Reset l r c) (b : WhiteBasis) (n : ℕ) {s : ℝ} (hs : s ≠ 0)
    (hspan : ∀ i : Paths.Slot, let K := span ℝ (b '' Iio n)
      shift (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ K) :
    ∃ (V : Osc n ≃ₗᵢ[ℂ] Osc n) (i : Paths.Slot ↪ Fin n),
      ∀ (j : Paths.Slot) (t : ℝ) (v : Osc n),
        let f := amplitude c.hbar (R.q j)
        let g := amplitude c.hbar (legLoad l r j)
        let read := fun u => WithLp.toLp 2 (readout b n u)
        let d := t • (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
        V (weylCoord 1 (t • (s⁻¹ • read (shift f))) (-(t • (s • read (resetMomentum f)))) v) =
          weylCoord 1 0 d (V v) ∧
        V (weylCoord 1 0 (-(t • (s • read (resetMomentum g)))) v) = weylCoord 1 d 0 (V v) := by
  obtain ⟨e,M,i,_,hV⟩ := pathReset_scaledCoordinateChart_factors R b n hs hspan
  let V := ((Geometry.PriorGaussian.quadraticPhase (-1) M).symm.trans
    (Geometry.PriorGaussian.linearChange e)).trans
      (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
  exact ⟨V, i, hV⟩

/-- For every frozen layout and reset, one finite white prefix contains
all of the two quadratures and the loads with all original label
weights. On that prefix, the oscillator unitary acts on the physical
reset Weyls and the original load Weyls on the same axes. -/
theorem pathReset_coordinateChart {c : Constants} {l : Layout} {r : ℝ} (R : Reset l r c) :
    ∃ (b : WhiteBasis) (n : ℕ) (V : Osc n ≃ₗᵢ[ℂ] Osc n) (i : Paths.Slot ↪ Fin n),
      (∀ j < n, ∀ m, Amplitude (weightAmp (labelWeight m) (Boson.frame b j))) ∧
      ∀ (j : Paths.Slot) (t : ℝ) (v : Osc n),
        let f := amplitude c.hbar (R.q j)
        let g := amplitude c.hbar (legLoad l r j)
        let read := fun u => WithLp.toLp 2 (readout b n u)
        let d := t • (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
        V (weylCoord 1 (t • read (shift f)) (-(t • read (resetMomentum f))) v) =
          weylCoord 1 0 d (V v) ∧
        V (weylCoord 1 0 (-(t • read (resetMomentum g))) v) = weylCoord 1 d 0 (V v) := by
  obtain ⟨b, n, hspan, hw⟩ := pathReset_weightedWhiteSpan R
  obtain ⟨V, i, hi⟩ := pathReset_scaledCoordinateChart R b n one_ne_zero hspan
  exact ⟨b, n, V, i, hw, fun j t v => by simpa only [inv_one, one_smul] using hi j t v⟩

end QG.Scalar.Laboratory
