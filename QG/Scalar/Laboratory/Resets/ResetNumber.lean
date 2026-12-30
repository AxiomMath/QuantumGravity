import QG.Scalar.Laboratory.Resets.ResetCoordinateRotation
import QG.Oscillator.NumberScale
import QG.Approximation.Symbols.Separable

/-! The ordinary number graph on Lebesgue Schwartz functions and its orthogonal covariance. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace LineDeriv Laplacian ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Spectral Recognition
open private coordinate_hasTemperateGrowth from QG.Oscillator.Schwartz

variable {n : ℕ}

private abbrev coordinateId (n : ℕ) : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc n :=
  LinearIsometryEquiv.refl ℂ _

private abbrev coordL2 (f : SchwartzMap (Coord n) ℂ) : Osc n := f.toLp 2 volume

private def radiusAction (f : SchwartzMap (Coord n) ℂ) : SchwartzMap (Coord n) ℂ :=
  ∑ i : Fin n, (schwartzCanonical 1 (.inl i) (schwartzCanonical 1 (.inl i) f) +
    schwartzCanonical 1 (.inr i) (schwartzCanonical 1 (.inr i) f))

private def numberAction (f : SchwartzMap (Coord n) ℂ) : SchwartzMap (Coord n) ℂ :=
  (2 : ℂ)⁻¹ • (radiusAction f - (n : ℂ) • f)

private theorem radiusAction_apply (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    radiusAction f x = (‖x‖ ^ 2 : ℝ) * f x - Δ (f : Coord n → ℂ) x := by
  rw [← SchwartzMap.laplacian_apply, SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [radiusAction, sum_apply, add_apply,
    EuclideanSpace.basisFun_apply, schwartzCanonical, LineDeriv.lineDerivOp_smul, smul_apply,
    smul_eq_mul, Complex.ofReal_one, mul_one]
  simp only [coordinate_hasTemperateGrowth, SchwartzMap.smulLeftCLM_apply_apply]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Complex.ofReal_sum,
    Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_eq_mul]
  push_cast
  linear_combination (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single i (1 : ℝ)} f)) x * Complex.I_sq

private theorem numberAction_symmetric (f g : SchwartzMap (Coord n) ℂ) :
    ⟪coordL2 (numberAction f), coordL2 g⟫_ℂ =
      ⟪coordL2 f, coordL2 (numberAction g)⟫_ℂ := by
  simp only [numberAction, radiusAction, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),
    map_smul, map_sub, map_sum, map_add, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_add_left, inner_add_right,
    map_inv₀, map_ofNat, Complex.conj_natCast]
  simp only [SchwartzMap.toLpCLM_apply, schwartzCanonical_symmetric]

private theorem numberAction_rep (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    numberAction f x = ((∑ i : Fin n,
        (canonical 1 (.inl i) (canonical 1 (.inl i) f) x +
        canonical 1 (.inr i) (canonical 1 (.inr i) f) x)) -
        ((1 : ℝ) * (n : ℕ) : ℝ) * f x) / (2 * (1 : ℝ)) := by
  have h (v : Variable n) : (schwartzCanonical 1 v f : Coord n → ℂ) =
      canonical 1 v f := funext (schwartzCanonical_apply 1 v f)
  simp only [numberAction, radiusAction, smul_apply, sub_apply,
    sum_apply, add_apply, schwartzCanonical_apply 1 _ (schwartzCanonical 1 _ f),
    h, smul_eq_mul, one_mul, Complex.ofReal_natCast, Complex.ofReal_one, mul_one, div_eq_mul_inv]
  ring

private theorem numberAction_graph (f : SchwartzMap (Coord n) ℂ) :
    Graph (number one_pos (coordinateId n)).operator (coordL2 f) (coordL2 (numberAction f)) := by
  let B := occupationBasis one_pos (coordinateId n)
  let fB (m : Occupation n) := schwartzRealize one_pos (unitPoly one_pos (coordinateId n) m)
  have hB (m : Occupation n) : B m = coordL2 (fB m) := by
    rw [show B m = _ from occupationBasis_apply _ _ _]
    rfl
  have hEv (m : Occupation n) : coordL2 (numberAction (fB m)) = (level m : ℂ) • B m := by
    have hf : Hermite 1 (fB m : Coord n → ℂ) := hermite_iff.mpr ⟨_, rfl⟩
    have hrep : Represents (coordinateId n) (B m) (fB m) := by
      rw [hB]
      exact (fB m).coeFn_toLp 2 volume
    obtain ⟨w, hw, hwrep⟩ := number_hermite one_pos (coordinateId n) (fB m) hf (B m) hrep
    have he : w = coordL2 (numberAction (fB m)) := by
      apply Lp.ext
      filter_upwards [hwrep, (numberAction (fB m)).coeFn_toLp 2 volume] with x hx hx'
      exact hx.trans ((numberAction_rep (fB m) x).symm.trans hx'.symm)
    have hEigen : Graph (number one_pos (coordinateId n)).operator (B m) ((level m : ℂ) • B m) :=
      (basisDiagonal B (fun m => (level m : ℝ))).graphAt freqMeas m
    exact he.symm.trans (graphUnique hw hEigen)
  apply (basisOperator B (fun m => (level m : ℝ)) _ _).mpr
  intro m
  calc
    B.repr (coordL2 (numberAction f)) m = ⟪B m, coordL2 (numberAction f)⟫_ℂ :=
      B.repr_apply_apply _ _
    _ = (level m : ℂ) * ⟪B m, coordL2 f⟫_ℂ := by
      let b : Osc n := B m
      change ⟪b, coordL2 (numberAction f)⟫_ℂ = (level m : ℂ) * ⟪b, coordL2 f⟫_ℂ
      have hb : b = coordL2 (fB m) := hB m
      have he : coordL2 (numberAction (fB m)) = (level m : ℂ) • b := hEv m
      calc
        _ = ⟪coordL2 (numberAction (fB m)), coordL2 f⟫_ℂ := by
          rw [hb, numberAction_symmetric]
        _ = _ := by rw [he, inner_smul_left, Complex.conj_natCast]
    _ = _ := by
      exact congrArg (fun z => ((level m : ℕ) : ℂ) * z) (B.repr_apply_apply _ _).symm

private def rotateSchwartz (e : Coord n ≃ₗᵢ[ℝ] Coord n) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      e.toContinuousLinearEquiv f

private theorem rotateSchwartz_apply (e : Coord n ≃ₗᵢ[ℝ] Coord n) (f : SchwartzMap (Coord n) ℂ)
    (x : Coord n) : rotateSchwartz e f x = f (e x) := rfl

private theorem coordL2_rotateSchwartz (e : Coord n ≃ₗᵢ[ℝ] Coord n)
    (f : SchwartzMap (Coord n) ℂ) : coordL2 (rotateSchwartz e f) = coordinateUnitary e (coordL2 f) := by
  apply Lp.ext
  have h := (f.coeFn_toLp 2 volume).comp_tendsto e.measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [(rotateSchwartz e f).coeFn_toLp 2 volume, coordinateUnitary_ae e (coordL2 f), h]
    with x hf hg hh
  exact hf.trans (hh.symm.trans hg.symm)

private theorem laplacian_rotate (e : Coord n ≃ₗᵢ[ℝ] Coord n) (f : SchwartzMap (Coord n) ℂ)
    (x : Coord n) :
    Δ (f ∘ e) x = Δ (f : Coord n → ℂ) (e x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map e)]
  change (∑ i, iteratedFDeriv ℝ 2 (f ∘ e.toContinuousLinearEquiv.toContinuousLinearMap) x
      ![b i, b i]) = _
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right (f.smooth 2) x (by simp)]
  simp only [OrthonormalBasis.map_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem numberAction_rotate (e : Coord n ≃ₗᵢ[ℝ] Coord n) (f : SchwartzMap (Coord n) ℂ) :
    numberAction (rotateSchwartz e f) = rotateSchwartz e (numberAction f) := by
  ext x
  simp only [numberAction, smul_apply, sub_apply, rotateSchwartz_apply,
    radiusAction_apply, e.norm_map]
  rw [show (rotateSchwartz e f : Coord n → ℂ) = f ∘ e from rfl, laplacian_rotate]

/-- The ordinary number graph on coordinate Schwartz inputs is preserved by orthogonal pullback. -/
theorem coordinateNumber_graph_of_schwartz
    (f : SchwartzMap (Coord n) ℂ) :
    ∃ w : Osc n, ∀ e : Coord n ≃ₗᵢ[ℝ] Coord n,
      Graph (number (H := oscillatorSpace n) one_pos (LinearIsometryEquiv.refl ℂ (oscillatorSpace n).E)).operator
        (coordinateUnitary e (f.toLp 2 volume)) (coordinateUnitary e w) := by
  refine ⟨coordL2 (numberAction f), fun u => ?_⟩
  simpa only [numberAction_rotate, coordL2_rotateSchwartz, coordL2, coordinateId] using numberAction_graph (rotateSchwartz u f)

end QG.Scalar.Laboratory
