import QG.Oscillator.StrongWeyl
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Exact transport of Lebesgue Weyl coordinates by real orthogonal maps. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ContinuousMap ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator

private def coordinatePull (e : Coord n ≃ₗᵢ[ℝ] Coord n) : Osc n →ₗᵢ[ℂ] Osc n :=
  Lp.compMeasurePreservingₗᵢ ℂ e e.measurePreserving

private theorem coordinatePull_ae (e : Coord n ≃ₗᵢ[ℝ] Coord n) (v : Osc n) :
    coordinatePull e v =ᵐ[volume] (v : Coord n → ℂ) ∘ e :=
  Lp.coeFn_compMeasurePreserving v e.measurePreserving

private theorem coordinatePull_cancel (e : Coord n ≃ₗᵢ[ℝ] Coord n) (v : Osc n) :
    coordinatePull e (coordinatePull e.symm v) = v := by
  apply Lp.ext
  have h := Filter.EventuallyEq.comp_tendsto (coordinatePull_ae e.symm v)
    e.measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [coordinatePull_ae e (coordinatePull e.symm v), h] with y h1 h2
  rw [h1]
  simp only [Function.comp_apply] at h2 ⊢
  rw [h2, e.symm_apply_apply]

/-- The (L^2) coordinate pullback of a real orthogonal transformation. -/
def coordinateUnitary (e : Coord n ≃ₗᵢ[ℝ] Coord n) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  LinearIsometryEquiv.ofSurjective (coordinatePull e)
    (fun v => ⟨coordinatePull e.symm v, coordinatePull_cancel e v⟩)

theorem coordinateUnitary_ae (e : Coord n ≃ₗᵢ[ℝ] Coord n) (v : Osc n) :
    coordinateUnitary e v =ᵐ[volume] (v : Coord n → ℂ) ∘ e :=
  coordinatePull_ae e v

theorem coordinateUnitary_symm (e : Coord n ≃ₗᵢ[ℝ] Coord n) :
    (coordinateUnitary e).symm = coordinateUnitary e.symm := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (coordinateUnitary e).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (coordinatePull_cancel e v).symm

/-- The Heisenberg action of a coordinate pullback rotates displacement
and modulation by the same real orthogonal map, with the midpoint phase. -/
theorem coordinateUnitary_weyl (e : Coord n ≃ₗᵢ[ℝ] Coord n) (h : ℝ) (q p : Coord n)
    (v : Osc n) : (coordinateUnitary e).symm (weylCoord h q p (coordinateUnitary e v)) =
      weylCoord h (e q) (e p) v := by
  rw [coordinateUnitary_symm]
  apply Lp.ext
  let U := coordinateUnitary e v
  let A := weylCoord h q p U
  let B := weylCoord h (e q) (e p) v
  have h1 := Filter.EventuallyEq.comp_tendsto (weylCoord_apply h q p U)
    e.symm.measurePreserving.quasiMeasurePreserving.tendsto_ae
  have h2 := Filter.EventuallyEq.comp_tendsto (coordinateUnitary_ae e v)
    ((measurePreserving_sub_right volume q).comp e.symm.measurePreserving).quasiMeasurePreserving.tendsto_ae
  filter_upwards [coordinateUnitary_ae e.symm A, h1, h2, weylCoord_apply h (e q) (e p) v]
    with y hA hW hU hB
  change coordinateUnitary e.symm A y = B y
  rw [hA]
  simp only [Function.comp_apply] at hW hU ⊢
  rw [hW, hU, hB]
  have hcoord : e (e.symm y - q) = y - e q := by rw [map_sub, e.apply_symm_apply]
  have hphase : ⟪p, e.symm y - (2 : ℝ)⁻¹ • q⟫_ℝ =
      ⟪e p, y - (2 : ℝ)⁻¹ • e q⟫_ℝ := by
    rw [← e.inner_map_map p, map_sub, map_smul, e.apply_symm_apply]
  rw [hcoord, hphase]

private def resetCoordinates (θ : Fin n → ℝ) (x : Coord (n+n)) : Coord (n+n) :=
  WithLp.toLp 2 (Fin.addCases
    (fun i => Real.cos (θ i) * x (Fin.castAdd n i) + Real.sin (θ i) * x (Fin.natAdd n i))
    (fun i => Real.cos (θ i) * x (Fin.natAdd n i) - Real.sin (θ i) * x (Fin.castAdd n i)))

private theorem resetCoordinates_left (θ : Fin n → ℝ) (x : Coord (n+n)) (i : Fin n) :
    resetCoordinates θ x (Fin.castAdd n i) =
      Real.cos (θ i) * x (Fin.castAdd n i) + Real.sin (θ i) * x (Fin.natAdd n i) := by
  simp only [resetCoordinates, WithLp.ofLp_toLp, Fin.addCases_left]

private theorem resetCoordinates_right (θ : Fin n → ℝ) (x : Coord (n+n)) (i : Fin n) :
    resetCoordinates θ x (Fin.natAdd n i) =
      Real.cos (θ i) * x (Fin.natAdd n i) - Real.sin (θ i) * x (Fin.castAdd n i) := by
  simp only [resetCoordinates, WithLp.ofLp_toLp, Fin.addCases_right]

private theorem resetCoordinates_cancel (θ : Fin n → ℝ) (x : Coord (n+n)) :
    resetCoordinates (-θ) (resetCoordinates θ x) = x := by
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  constructor <;> intro i <;>
    simp only [resetCoordinates_left, resetCoordinates_right, Pi.neg_apply, Real.cos_neg, Real.sin_neg]
  · calc
      _ = (Real.cos (θ i)^2 + Real.sin (θ i)^2) * x (Fin.castAdd n i) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]
  · calc
      _ = (Real.cos (θ i)^2 + Real.sin (θ i)^2) * x (Fin.natAdd n i) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]

/-- Independent two-slot rotations acting simultaneously on the two
coordinate families. The inverse uses the actual negative angles. -/
def resetCoordinateRotation (θ : Fin n → ℝ) : Coord (n+n) ≃ₗᵢ[ℝ] Coord (n+n) where
  toFun := resetCoordinates θ
  invFun := resetCoordinates (-θ)
  left_inv := resetCoordinates_cancel θ
  right_inv x := by simpa only [neg_neg] using resetCoordinates_cancel (-θ) x
  map_add' x y := by
    apply PiLp.ext
    rw [Fin.forall_fin_add]
    constructor <;> intro i <;>
      simp only [resetCoordinates_left, resetCoordinates_right, PiLp.add_apply] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    rw [Fin.forall_fin_add]
    constructor <;> intro i <;>
      simp only [resetCoordinates_left, resetCoordinates_right, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖resetCoordinates θ x‖ ^ 2 = ‖x‖ ^ 2
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, ← Finset.sum_add_distrib,
      resetCoordinates_left, resetCoordinates_right, Real.norm_eq_abs, sq_abs]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (Real.cos (θ i)^2 + Real.sin (θ i)^2) *
          (x (Fin.castAdd n i)^2 + x (Fin.natAdd n i)^2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]

theorem resetCoordinateRotation_left (θ : Fin n → ℝ) (x : Coord (n+n)) (i : Fin n) :
    resetCoordinateRotation θ x (Fin.castAdd n i) =
      Real.cos (θ i) * x (Fin.castAdd n i) + Real.sin (θ i) * x (Fin.natAdd n i) :=
  resetCoordinates_left θ x i

theorem resetCoordinateRotation_right (θ : Fin n → ℝ) (x : Coord (n+n)) (i : Fin n) :
    resetCoordinateRotation θ x (Fin.natAdd n i) =
      Real.cos (θ i) * x (Fin.natAdd n i) - Real.sin (θ i) * x (Fin.castAdd n i) :=
  resetCoordinates_right θ x i

theorem resetCoordinateRotation_zero :
    resetCoordinateRotation (0 : Fin n → ℝ) = LinearIsometryEquiv.refl ℝ (Coord (n+n)) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  constructor
  · intro i
    change resetCoordinateRotation (0 : Fin n → ℝ) x (Fin.castAdd n i) = x (Fin.castAdd n i)
    rw [resetCoordinateRotation_left]
    simp
  · intro i
    change resetCoordinateRotation (0 : Fin n → ℝ) x (Fin.natAdd n i) = x (Fin.natAdd n i)
    rw [resetCoordinateRotation_right]
    simp

private theorem resetCoordinateRotation_joint :
    Continuous (fun z : (Fin n → ℝ) × Coord (n+n) => resetCoordinateRotation z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+n) => ℝ)).comp
  apply continuous_pi
  rw [Fin.forall_fin_add]
  constructor <;> intro i
  · change Continuous (fun z : (Fin n → ℝ) × Coord (n+n) =>
      resetCoordinateRotation z.1 z.2 (Fin.castAdd n i))
    simp only [resetCoordinateRotation_left]
    fun_prop
  · change Continuous (fun z : (Fin n → ℝ) × Coord (n+n) =>
      resetCoordinateRotation z.1 z.2 (Fin.natAdd n i))
    simp only [resetCoordinateRotation_right]
    fun_prop

/-- The full reset rotation acts strongly continuously on ordinary
coordinate wavefunctions for all real angles. -/
theorem resetCoordinateUnitary_continuous :
    Continuous (fun z : (Fin n → ℝ) × Osc (n+n) => coordinateUnitary (resetCoordinateRotation z.1) z.2) := by
  let R (θ : Fin n → ℝ) : C(Coord (n+n), Coord (n+n)) :=
    ⟨resetCoordinateRotation θ, (resetCoordinateRotation θ).continuous⟩
  have hR : Continuous R := ContinuousMap.continuous_of_continuous_uncurry R resetCoordinateRotation_joint
  exact continuous_snd.compMeasurePreservingLp (hR.comp continuous_fst)
    (fun z => (resetCoordinateRotation z.1).measurePreserving) ENNReal.ofNat_ne_top

end QG.Scalar.Laboratory
