import QG.Scalar.Laboratory.Resets.SelectedResetRotation

/-! Pullback between two finite Lebesgue oscillator carriers, with exact
composition and the normalization of their vacua preserved. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness Records

variable {n m d : ℕ}

private def reindexCoordinatePull (e : Coord n ≃ₗᵢ[ℝ] Coord m) : Osc m →ₗᵢ[ℂ] Osc n :=
  Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving

private theorem reindexCoordinatePull_ae (e : Coord n ≃ₗᵢ[ℝ] Coord m) (v : Osc m) :
    reindexCoordinatePull e v =ᵐ[volume] (v : Coord m → ℂ) ∘ e :=
  Lp.coeFn_compMeasurePreserving v e.measurePreserving

private theorem reindexCoordinatePull_cancel (e : Coord n ≃ₗᵢ[ℝ] Coord m) (v : Osc n) :
    reindexCoordinatePull e (reindexCoordinatePull e.symm v) = v := by
  apply Lp.ext
  have h := (reindexCoordinatePull_ae e.symm v).comp_tendsto
    e.measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [reindexCoordinatePull_ae e (reindexCoordinatePull e.symm v), h] with y h1 h2
  rw [h1]
  simp only [Function.comp_apply] at h2 ⊢
  rw [h2, e.symm_apply_apply]

/-- Orthogonal pullback between presentations with equally many Lebesgue coordinates. -/
def reindexCoordinateUnitary (e : Coord n ≃ₗᵢ[ℝ] Coord m) : Osc m ≃ₗᵢ[ℂ] Osc n :=
  LinearIsometryEquiv.ofSurjective (reindexCoordinatePull e)
    (fun v => ⟨reindexCoordinatePull e.symm v, reindexCoordinatePull_cancel e v⟩)

theorem reindexCoordinateUnitary_ae (e : Coord n ≃ₗᵢ[ℝ] Coord m) (v : Osc m) :
    reindexCoordinateUnitary e v =ᵐ[volume] (v : Coord m → ℂ) ∘ e :=
  reindexCoordinatePull_ae e v

theorem reindexCoordinateUnitary_same (e : Coord n ≃ₗᵢ[ℝ] Coord n) :
    reindexCoordinateUnitary e = coordinateUnitary e := rfl

theorem reindexCoordinateUnitary_symm (e : Coord n ≃ₗᵢ[ℝ] Coord m) :
    (reindexCoordinateUnitary e).symm = reindexCoordinateUnitary e.symm := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (reindexCoordinateUnitary e).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (reindexCoordinatePull_cancel e v).symm

theorem reindexCoordinateUnitary_trans (e : Coord n ≃ₗᵢ[ℝ] Coord m)
    (f : Coord m ≃ₗᵢ[ℝ] Coord d) :
    reindexCoordinateUnitary (e.trans f) =
      (reindexCoordinateUnitary f).trans (reindexCoordinateUnitary e) := by
  apply LinearIsometryEquiv.ext
  intro v
  apply Lp.ext
  have h := (reindexCoordinateUnitary_ae f v).comp_tendsto
    e.measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [reindexCoordinateUnitary_ae (e.trans f) v,
    reindexCoordinateUnitary_ae e (reindexCoordinateUnitary f v), h] with y h1 h2 h3
  rw [LinearIsometryEquiv.trans_apply, h1, h2]
  exact h3.symm

theorem reindexCoordinateUnitary_apply_weyl (e : Coord n ≃ₗᵢ[ℝ] Coord m)
    (h : ℝ) (q p : Coord m) (v : Osc m) :
    reindexCoordinateUnitary e (weylCoord h q p v) =
      weylCoord h (e.symm q) (e.symm p) (reindexCoordinateUnitary e v) := by
  apply Lp.ext
  let U := reindexCoordinateUnitary e v
  let A := weylCoord h q p v
  let B := weylCoord h (e.symm q) (e.symm p) U
  have h1 := Filter.EventuallyEq.comp_tendsto (weylCoord_apply h q p v)
    e.measurePreserving.quasiMeasurePreserving.tendsto_ae
  have h2 := (reindexCoordinateUnitary_ae e v).comp_tendsto
    (measurePreserving_sub_right volume (e.symm q)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [reindexCoordinateUnitary_ae e A, h1, h2,
    weylCoord_apply h (e.symm q) (e.symm p) U] with x hA hW hU hB
  change reindexCoordinateUnitary e A x = B x
  rw [hA]
  simp only [Function.comp_apply] at hW hU ⊢
  rw [hW, hB, hU]
  have hcoord : e (x - e.symm q) = e x - q := by rw [map_sub, e.apply_symm_apply]
  have hphase : ⟪e.symm p, x - (2 : ℝ)⁻¹ • e.symm q⟫_ℝ =
      ⟪p, e x - (2 : ℝ)⁻¹ • q⟫_ℝ := by
    rw [← e.inner_map_map (e.symm p), map_sub, map_smul, e.apply_symm_apply, e.apply_symm_apply]
  rw [hcoord, hphase]

/-- The ordinary vacuum is the same radial Gaussian under a reindexing
of equally many real coordinates. -/
theorem reindexCoordinateUnitary_vacuum (e : Coord n ≃ₗᵢ[ℝ] Coord m) :
    reindexCoordinateUnitary e (coordinateVacuum m) = coordinateVacuum n := by
  have hm : n = m := by
    have h := e.toLinearEquiv.finrank_eq
    simpa using h
  subst m
  rw [reindexCoordinateUnitary_same]
  exact coordinateUnitary_preserves_vacuum e

end QG.Scalar.Laboratory
