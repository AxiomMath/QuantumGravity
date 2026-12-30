import QG.Scalar.Laboratory.Resets.ResetCoordinateFourier

/-! The finite Schrödinger implementation of the terminal symplectic
factorization. Each factor uses the same physical Weyl convention. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Evaporation.TerminalOscillatorLift

open QG.ScalarModel QG.Oscillator QG.Scalar.Geometry.PriorGaussian QG.Scalar.Laboratory

variable {n : ℕ}

private theorem exchange_symm_weyl {h : ℝ} (hh : h ≠ 0) (q p : Coord n) (v : Osc n) :
    (resetCoordinateExchange n hh).symm (weylCoord h q p v) =
      weylCoord h p (-q) ((resetCoordinateExchange n hh).symm v) := by
  apply (resetCoordinateExchange n hh).injective
  rw [LinearIsometryEquiv.apply_symm_apply, resetCoordinateExchange_weyl, neg_neg,
    LinearIsometryEquiv.apply_symm_apply]

/-- An upper shear is the ordinary lower shear conjugated by the
normalized Fourier interchange. -/
def upperShear {h : ℝ} (hh : h ≠ 0) (M : Coord n →L[ℝ] Coord n) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  ((resetCoordinateExchange n hh).trans (quadraticPhase h (-M))).trans
    (resetCoordinateExchange n hh).symm

theorem upperShear_weyl {h : ℝ} (hh : h ≠ 0) (M : Coord n →L[ℝ] Coord n)
    (hM : M.adjoint = M) (q p : Coord n) (v : Osc n) :
    upperShear hh M (weylCoord h q p v) = weylCoord h (q + M p) p (upperShear hh M v) := by
  have hsym (x y : Coord n) : ⟪(-M) x,y⟫_ℝ = ⟪x,(-M) y⟫_ℝ := by
    simpa only [map_neg, hM] using ((-M).adjoint_inner_right x y).symm
  simp only [upperShear, LinearIsometryEquiv.trans_apply, resetCoordinateExchange_weyl,
    quadraticPhase_weylCoord h (-M) hsym, exchange_symm_weyl, neg_apply,
    map_neg, neg_neg]

/-- The three factors act on the same oscillator space with its original
Lebesgue measure. `A` is the position block, with no change of Weyl units. -/
def lift {h : ℝ} (hh : h ≠ 0) (A : Coord n ≃L[ℝ] Coord n)
    (K M : Coord n →L[ℝ] Coord n) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  ((upperShear hh M).trans (linearChange A.symm)).trans (quadraticPhase h K)

theorem lift_weyl {h : ℝ} (hh : h ≠ 0) (A : Coord n ≃L[ℝ] Coord n)
    (K M : Coord n →L[ℝ] Coord n) (hK : K.adjoint = K) (hM : M.adjoint = M)
    (q p : Coord n) (v : Osc n) :
    lift hh A K M (weylCoord h q p v) =
      weylCoord h (A (q + M p)) (A.symm.toContinuousLinearMap.adjoint p + K (A (q + M p)))
        (lift hh A K M v) := by
  have hsym (x y : Coord n) : ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ := by
    simpa only [hK] using (K.adjoint_inner_right x y).symm
  simp only [lift, LinearIsometryEquiv.trans_apply, upperShear_weyl hh M hM,
    linearChange_weylCoord, ContinuousLinearEquiv.symm_symm, quadraticPhase_weylCoord h K hsym]

end QG.Scalar.Evaporation.TerminalOscillatorLift
