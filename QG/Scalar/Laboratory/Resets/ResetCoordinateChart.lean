import QG.Scalar.Laboratory.Resets.PathResetFrame
import QG.Scalar.Laboratory.Resets.ResetCoordinateShear

/-! A single finite oscillator chart for the four reset pairs. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Geometry.PriorGaussian ContinuousLinearMap

set_option synthInstance.maxHeartbeats 120000 in
private def resetStandardSplit {n k : ℕ} (i : (Paths.Slot ⊕ Fin k) ≃ Fin n) :
    Coord n ≃L[ℝ] PathResetCoordinates × Coord k :=
  ((WithLp.linearEquiv 2 ℝ _).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ i).trans
      ((LinearEquiv.sumPiEquivProdPi ℝ Paths.Slot (Fin k) (fun _ => ℝ)).trans
        (LinearEquiv.prodCongr (WithLp.linearEquiv 2 ℝ _).symm
          (WithLp.linearEquiv 2 ℝ _).symm)))).toContinuousLinearEquiv

private theorem resetStandardSplit_inl {n k : ℕ} (i : (Paths.Slot ⊕ Fin k) ≃ Fin n)
    (v : Coord n) (j : Paths.Slot) :
    (resetStandardSplit i v).1 j = v (i (.inl j)) := rfl

private theorem resetStandardSplit_basis {n k : ℕ} (i : (Paths.Slot ⊕ Fin k) ≃ Fin n)
    (j : Paths.Slot) :
    resetStandardSplit i ((EuclideanSpace.basisFun (Fin n) ℝ) (i (.inl j))) =
      ((EuclideanSpace.basisFun Paths.Slot ℝ) j, 0) := by
  apply Prod.ext
  · ext t
    rw [resetStandardSplit_inl]
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  · ext t
    change (EuclideanSpace.basisFun (Fin n) ℝ) (i (.inl j)) (i (.inr t)) = 0
    simp [EuclideanSpace.basisFun_apply]

/-- Dual translations and momenta can be aligned to the same four
coordinate axes, with the whole complement retained. -/
theorem resetCoordinateChart_exists {n : ℕ}
    (U P : PathResetCoordinates →L[ℝ] Coord n)
    (h : P.adjoint.comp U = ContinuousLinearMap.id ℝ PathResetCoordinates) :
    ∃ (e : Coord n ≃L[ℝ] Coord n) (i : Paths.Slot ↪ Fin n),
      ∀ j : Paths.Slot,
        let a := (EuclideanSpace.basisFun Paths.Slot ℝ) j
        let b := (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
        e b = U a ∧ e.toContinuousLinearMap.adjoint (P a) = b := by
  let K := LinearMap.ker P.adjoint.toLinearMap
  let k := Module.finrank ℝ K
  let actual := resetConfigurationSplit U P.adjoint h
  have hcard : Fintype.card (Paths.Slot ⊕ Fin k) = Fintype.card (Fin n) := by
    have hf := actual.toLinearEquiv.finrank_eq
    change Module.finrank ℝ (Coord n) = Module.finrank ℝ (PathResetCoordinates × K) at hf
    simpa [Module.finrank_prod, k, finrank_euclideanSpace] using hf.symm
  let i := Fintype.equivOfCardEq hcard
  let std := resetStandardSplit i
  let tail := (stdOrthonormalBasis ℝ K).repr.symm.toContinuousLinearEquiv
  let prod := (ContinuousLinearEquiv.refl ℝ PathResetCoordinates).prodCongr tail
  let e := std.trans (prod.trans actual.symm)
  refine ⟨e, ⟨fun j => i (.inl j), fun _ _ h => Sum.inl.inj (i.injective h)⟩, fun j => ?_⟩
  dsimp only
  let a := (EuclideanSpace.basisFun Paths.Slot ℝ) j
  let b := (EuclideanSpace.basisFun (Fin n) ℝ) (i (.inl j))
  change e b = U a ∧ e.toContinuousLinearMap.adjoint (P a) = b
  constructor
  · apply actual.injective
    have hs : std b = (a, 0) := resetStandardSplit_basis i j
    change actual (actual.symm (prod (std b))) = actual (U a)
    rw [actual.apply_symm_apply, hs, resetConfigurationSplit_operated]
    change (a, tail 0) = (a, 0)
    rw [map_zero]
  · apply ext_inner_right ℝ
    intro v
    have hp : P.adjoint (e v) = (std v).1 := by
      have he : actual (e v) = prod (std v) := actual.apply_symm_apply _
      exact congrArg Prod.fst he
    rw [ContinuousLinearMap.adjoint_inner_left, ← P.adjoint_inner_right]
    change ⟪a, P.adjoint (e v)⟫_ℝ = _
    rw [hp]
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner]
    exact resetStandardSplit_inl i v j

/-- The explicit linear change and inverse quadratic phase send all
reset pairs to standard coordinate Weyls. -/
theorem resetCoordinateChart_weyl_factors {n : ℕ}
    (U W P : PathResetCoordinates →L[ℝ] Coord n)
    (h : P.adjoint.comp U = ContinuousLinearMap.id ℝ PathResetCoordinates)
    (hs : (U.adjoint.comp W).adjoint = U.adjoint.comp W) (hbar : ℝ) :
    ∃ (e : Coord n ≃L[ℝ] Coord n) (M : Coord n →L[ℝ] Coord n) (i : Paths.Slot ↪ Fin n),
      M.adjoint = M ∧
      let V := (quadraticPhase hbar M).symm.trans (linearChange e)
      ∀ (j : Paths.Slot) (t : ℝ) (v : Osc n),
        let a := t • (EuclideanSpace.basisFun Paths.Slot ℝ) j
        let b := t • (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
        V (weylCoord hbar (U a) (W a) v) = weylCoord hbar b 0 (V v) ∧
        V (weylCoord hbar 0 (P a) v) = weylCoord hbar 0 b (V v) := by
  obtain ⟨e, i, hi⟩ := resetCoordinateChart_exists U P h
  let M := resetSymmetricExtension U W P.adjoint
  have hM := resetSymmetricExtension_adjoint U W P.adjoint hs
  let phase := quadraticPhase hbar M
  refine ⟨e, M, i, hM, fun j t v => ?_⟩
  dsimp only [LinearIsometryEquiv.trans_apply]
  let a := t • (EuclideanSpace.basisFun Paths.Slot ℝ) j
  let b := t • (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
  change (linearChange e) (phase.symm (weylCoord hbar (U a) (W a) v)) =
      weylCoord hbar b 0 _ ∧
    (linearChange e) (phase.symm (weylCoord hbar 0 (P a) v)) = weylCoord hbar 0 b _
  have hU : e.symm (U a) = b := by
    apply e.injective
    rw [e.apply_symm_apply]
    change U (t • _) = e (t • _)
    rw [map_smul, map_smul, (hi j).1]
  have hP : e.toContinuousLinearMap.adjoint (P a) = b := by
    change e.toContinuousLinearMap.adjoint (P (t • _)) = t • _
    rw [map_smul, map_smul, (hi j).2]
  have hphase (q p : Coord n) :
      phase.symm (weylCoord hbar q p v) = weylCoord hbar q (p - M q) (phase.symm v) := by
    have hw := resetCoordinateShear_weyl hbar M hM q p (phase.symm v)
    change phase.symm (weylCoord hbar q p (phase (phase.symm v))) = _ at hw
    rw [phase.apply_symm_apply] at hw
    exact hw
  constructor
  · rw [hphase]
    change (linearChange e) (weylCoord hbar (U a) (W a -
      resetSymmetricExtension U W P.adjoint (U a)) _) = _
    rw [resetSymmetricExtension_apply U W P.adjoint h hs,
      sub_self, linearChange_weylCoord, hU, map_zero]
  · rw [hphase, map_zero, sub_zero, linearChange_weylCoord, map_zero, hP]

/-- The chart unitary sends the sheared reset pairs to standard position
and momentum Weyls. Their spectator coordinates are zero. -/
theorem resetCoordinateChart_weyl {n : ℕ}
    (U W P : PathResetCoordinates →L[ℝ] Coord n)
    (h : P.adjoint.comp U = ContinuousLinearMap.id ℝ PathResetCoordinates)
    (hs : (U.adjoint.comp W).adjoint = U.adjoint.comp W) (hbar : ℝ) :
    ∃ (V : Osc n ≃ₗᵢ[ℂ] Osc n) (i : Paths.Slot ↪ Fin n),
      ∀ (j : Paths.Slot) (t : ℝ) (v : Osc n),
        let a := t • (EuclideanSpace.basisFun Paths.Slot ℝ) j
        let b := t • (EuclideanSpace.basisFun (Fin n) ℝ) (i j)
        V (weylCoord hbar (U a) (W a) v) = weylCoord hbar b 0 (V v) ∧
        V (weylCoord hbar 0 (P a) v) = weylCoord hbar 0 b (V v) := by
  obtain ⟨e,M,i,_,hV⟩ := resetCoordinateChart_weyl_factors U W P h hs hbar
  exact ⟨(quadraticPhase hbar M).symm.trans (linearChange e), i, hV⟩

end QG.Scalar.Laboratory
