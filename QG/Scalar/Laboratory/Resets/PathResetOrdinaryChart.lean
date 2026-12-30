import QG.Scalar.Laboratory.Resets.ResetOrdinarySplit

/-! The canonical reset and load labels in the ordinary Fock factor. -/

noncomputable section

open Filter MeasureTheory Set Submodule
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Recognition

open private resetPrefixAssemble from QG.Scalar.Laboratory.Resets.PathResetCoordinateChart
open private whiteSqrt from QG.Scalar.Laboratory.Resets.ResetOrdinaryPlane
open private resetP_shift from QG.Scalar.Laboratory.Resets.PathResetFrame

private theorem resetPlaneAmplitude_smul {n : ℕ} (b : WhiteBasis) (t : ℝ)
    (z : PhaseSpace n) :
    resetPlaneAmplitude b (t • z) =ᵐ[volume] (t : ℂ) • resetPlaneAmplitude b z := by
  let a := resetPrefixAssemble b n
  change _ • configuration (a (t • z.snd)) + _ • configuration (a (t • z.fst)) =ᵐ[volume] _
  rw [map_smul, map_smul]
  refine (((config_smul _ _).const_smul (-(whiteSqrt : ℂ))).add
    ((config_smul _ _).const_smul (Complex.I * (whiteSqrt : ℂ)))).trans ?_
  apply EventuallyEq.of_eq
  change _ = (t : ℂ) • (-(whiteSqrt : ℂ) • configuration (a z.snd) +
    (Complex.I * (whiteSqrt : ℂ)) • configuration (a z.fst))
  rw [smul_add, smul_comm (-(whiteSqrt : ℂ)), smul_comm (Complex.I * (whiteSqrt : ℂ))]

private theorem resetCoordinateOp {n : ℕ} (V : Osc n ≃ₗᵢ[ℂ] Osc n) (q p Q P : Coord n)
    (h : ∀ v, V (weylCoord 1 q p v) = weylCoord 1 Q P (V v)) :
    pullOp V (unitaryOp (H := oscillatorSpace n) (weylCoord 1 Q P)) =
      unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p) := by
  ext v
  change V.symm (weylCoord 1 Q P (V v)) = weylCoord 1 q p v
  exact (congrArg V.symm (h (show Osc n from v)).symm).trans (V.symm_apply_apply _)

/-- The real configuration change, quadratic phase and Fourier exchange
are retained in the ordinary Fock chart of the physical reset Weyls. -/
theorem pathReset_ordinaryChart_factors {c : Constants} {H : Hilbert} (S : Sectors H)
    {l : Layout} {r : ℝ} (R : Reset l r c) (b : WhiteBasis) (n : ℕ)
    (hspan : ∀ i : Paths.Slot, let K := span ℝ (b '' Iio n)
      shift (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ K) :
    ∃ (K : Hilbert) (F : Split (oscillatorSpace n) K H) (v : K.E)
      (e : Coord n ≃L[ℝ] Coord n) (M : Coord n →L[ℝ] Coord n) (i : Paths.Slot ↪ Fin n),
      M.adjoint = M ∧ ‖v‖ = 1 ∧ F.pair (coordinateVacuum n) v = S.vac ∧
      (∀ z : PhaseSpace n, F.left.pull
        (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
          unitaryOp (S.displacement (resetPlaneAmplitude b z))) ∧
      let V := ((Geometry.PriorGaussian.quadraticPhase (-1) M).symm.trans
        (Geometry.PriorGaussian.linearChange e)).trans
          (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
      ∀ (j : Paths.Slot) (t : ℝ),
        let d := t • (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
        F.left.pull (pullOp V (unitaryOp (H := oscillatorSpace n) (weylCoord 1 0 d))) =
          unitaryOp (S.displacement (amplitude c.hbar (t • R.q j))) ∧
        F.left.pull (pullOp V (unitaryOp (H := oscillatorSpace n) (weylCoord 1 d 0))) =
          unitaryOp (S.displacement (amplitude c.hbar (t • legLoad l r j))) := by
  let s := Real.sqrt 2
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  obtain ⟨e,M,i,hM,hV⟩ := pathReset_scaledCoordinateChart_factors R b n hs hspan
  obtain ⟨K, F, v, hv, hpair, hF⟩ := resetOrdinary_split S b n
  refine ⟨K,F,v,e,M,i,hM,hv,hpair,hF,fun j t => ?_⟩
  let V := ((Geometry.PriorGaussian.quadraticPhase (-1) M).symm.trans
    (Geometry.PriorGaussian.linearChange e)).trans
      (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
  let f := amplitude c.hbar (R.q j)
  let g := amplitude c.hbar (legLoad l r j)
  let d := t • (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
  have hD {z : Label} (h₁ : shift (amplitude c.hbar z) ∈ span ℝ (b '' Iio n))
      (h₂ : resetMomentum (amplitude c.hbar z) ∈ span ℝ (b '' Iio n)) :
      let y := t • resetPlanePoint b n (amplitude c.hbar z)
      F.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 y.fst y.snd)) =
        unitaryOp (S.displacement (amplitude c.hbar (t • z))) := by
    intro y
    rw [hF y, amplitude_smul_label]
    have ha := amplitude_valid c.quantum z
    have he := (resetPlaneAmplitude_smul b t (resetPlanePoint b n (amplitude c.hbar z))).trans
      ((resetPlaneAmplitude_recovers b n ha h₁ h₂).const_smul (t : ℂ))
    rw [S.displacement_congr (resetPlaneAmplitude_valid b y) (amplitude_smul _ ha) he]
    rfl
  have hzero : shift g = 0 := resetP_shift (c := c) (l := l) (r := r) j
  constructor
  · have h := hD (hspan j).1 (hspan j).2.1
    rw [← h]
    congr 1
    apply resetCoordinateOp
    intro u
    have hu := (hV j t u).1
    change V (weylCoord 1 (t • (s⁻¹ • WithLp.toLp 2 (readout b n (shift f))))
      (t • ((-s) • WithLp.toLp 2 (readout b n (resetMomentum f)))) u) = _
    simpa only [neg_smul, smul_neg] using hu
  · have hmem : shift g ∈ span ℝ (b '' Iio n) := by
      rw [hzero]
      exact zero_mem _
    have h := hD (z := legLoad l r j) hmem (hspan j).2.2
    rw [← h]
    congr 1
    apply resetCoordinateOp
    intro u
    have hu := (hV j t u).2
    change V (weylCoord 1 (t • (s⁻¹ • WithLp.toLp 2 (readout b n (shift g))))
      (t • ((-s) • WithLp.toLp 2 (readout b n (resetMomentum g)))) u) = _
    rw [hzero]
    have hz : WithLp.toLp 2 (readout b n (0 : realFrameSpace)) = (0 : Coord n) := by
      apply PiLp.ext
      intro j
      exact inner_zero_right ..
    simpa only [hz, smul_zero, neg_smul, smul_neg] using hu

/-- The exact original reset displacements are the indicated coordinate
Weyls of one ordinary finite Fock factor, in the same modes as the
vacuum splitting. The full remaining Fock carrier is retained. -/
theorem pathReset_ordinaryChart {c : Constants} {H : Hilbert} (S : Sectors H)
    {l : Layout} {r : ℝ} (R : Reset l r c) (b : WhiteBasis) (n : ℕ)
    (hspan : ∀ i : Paths.Slot, let K := span ℝ (b '' Iio n)
      shift (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (R.q i)) ∈ K ∧
      resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ K) :
    ∃ (K : Hilbert) (F : Split (oscillatorSpace n) K H) (v : K.E)
      (V : Osc n ≃ₗᵢ[ℂ] Osc n) (i : Paths.Slot ↪ Fin n),
      ‖v‖ = 1 ∧ F.pair (coordinateVacuum n) v = S.vac ∧
      ∀ (j : Paths.Slot) (t : ℝ),
        let d := t • (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
        F.left.pull (pullOp V (unitaryOp (H := oscillatorSpace n) (weylCoord 1 0 d))) =
          unitaryOp (S.displacement (amplitude c.hbar (t • R.q j))) ∧
        F.left.pull (pullOp V (unitaryOp (H := oscillatorSpace n) (weylCoord 1 d 0))) =
          unitaryOp (S.displacement (amplitude c.hbar (t • legLoad l r j))) := by
  obtain ⟨K,F,v,e,M,i,_,hv,hpair,_,hW⟩ := pathReset_ordinaryChart_factors S R b n hspan
  let V := ((Geometry.PriorGaussian.quadraticPhase (-1) M).symm.trans
    (Geometry.PriorGaussian.linearChange e)).trans
      (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
  exact ⟨K,F,v,V,i,hv,hpair,hW⟩

end QG.Scalar.Laboratory
