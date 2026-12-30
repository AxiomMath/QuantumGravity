import QG.Scalar.Laboratory.Resets.PhaseDifferential
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberMultiplier

/-! Arbitrary finite weighted output rows of the cubic phase lowering error. -/

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Boson Spectral Recognition Approximation
open private coordL2 coordinateId numberAction numberAction_graph from QG.Scalar.Laboratory.Resets.ResetNumber
open private stdRead stdRead_apply from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private phaseAt from QG.Scalar.Laboratory.Resets.CubicPhaseNumber

variable {n : ℕ}

/-- The actual spectral output of one plus number on a coordinate Schwartz input. -/
theorem coordinateSchwartz_numberGraph (f : SchwartzMap (Coord n) ℂ) :
    Graph (numberOp one_pos (coordinateId n) 1) (coordL2 f)
      (coordL2 f + coordL2 (numberAction f)) := by
  let b := occupationBasis one_pos (coordinateId n)
  apply (numberOp_graph one_pos (coordinateId n) 1 _ _).mpr
  intro m
  have h := (basisOperator b (fun m => (level m : ℝ)) _ _).mp (numberAction_graph f) m
  let v : (oscillatorSpace n).E := coordL2 f
  let w : (oscillatorSpace n).E := coordL2 (numberAction f)
  change b.repr (v + w) m = (powerWeight 1 m : ℂ) * b.repr v m
  calc
    b.repr (v + w) m = ⟪b m, v + w⟫_ℂ := b.repr_apply_apply _ _
    _ = ⟪b m, v⟫_ℂ + ⟪b m, w⟫_ℂ := inner_add_right _ _ _
    _ = b.repr v m + b.repr w m :=
      congrArg₂ (· + ·) (b.repr_apply_apply v m).symm (b.repr_apply_apply w m).symm
    _ = (powerWeight 1 m : ℂ) * b.repr v m := by
      rw [show b.repr w m = ((level m : ℝ) : ℂ) * b.repr v m from h,
        powerWeight, pow_one, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]

/-- Contract the first tensor slot against the weighted row, including the
exact scalar of the differentiated phase. -/
def cubicDerivativeKernel (B : CoordinateCubic n) (t : ℝ) (C : Fin n → ℂ) : WickKernel n :=
  fun ad => ∑ i, (3 * Complex.I * (t : ℂ)) * C i * (B i ad.1 ad.2 : ℂ)

private theorem cubicDerivativeKernel_symm (B : CoordinateCubic n) (hB : CubicSymmetric B)
    (t : ℝ) (C : Fin n → ℂ) (a d : Fin n) :
    cubicDerivativeKernel B t C (a, d) = cubicDerivativeKernel B t C (d, a) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hB.2 i a d]

private theorem varianceOne_pair (a d : Fin n) (x : Coord n) :
    (scale 1 : ℂ)⁻¹ ^ 2 * (x a : ℂ) * (x d : ℂ) - (if a = d then 1 else 0) =
      ((stdRead n x a * stdRead n x d - (if a = d then 1 else 0) : ℝ) : ℂ) := by
  have hs : (scale 1 : ℂ)⁻¹ ^ 2 = 2 := by
    rw [inv_pow, scale_sq one_pos]
    norm_num
  have hr : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hs, stdRead_apply, stdRead_apply]
  by_cases h : a = d
  · subst a
    simp only [ite_true, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
    linear_combination -hr * (x d : ℂ) * (x d : ℂ)
  · simp only [h, ite_false, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_zero]
    linear_combination -hr * (x a : ℂ) * (x d : ℂ)

theorem cubicDerivativeKernel_symbol (B : CoordinateCubic n) (t : ℝ)
    (C : Fin n → ℂ) (x : Coord n) :
    wickNumberSymbol 1 (cubicDerivativeKernel B t C) x =
      ∑ i, (3 * Complex.I * (t : ℂ)) * C i * (wickQuad (B i) (stdRead n x) : ℂ) := by
  let v (a d : Fin n) : ℂ :=
    ((stdRead n x a * stdRead n x d - (if a = d then 1 else 0) : ℝ) : ℂ)
  let c (i : Fin n) : ℂ := (3 * Complex.I * (t : ℂ)) * C i
  calc
    _ = ∑ ad : Fin n × Fin n, ∑ i, (c i * (B i ad.1 ad.2 : ℂ)) * v ad.1 ad.2 := by
      simp only [wickNumberSymbol, varianceOne_pair, cubicDerivativeKernel, Finset.sum_mul, c, v]
    _ = ∑ i, ∑ a, ∑ d, (c i * (B i a d : ℂ)) * v a d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
    _ = _ := by
      simp only [wickQuad, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, c, v, mul_assoc]

/-- A weighted row of normalized lowering errors, before embedding in the
full carrier. The coefficients already include the chosen output weights. -/
def cubicLowerRow (B : CoordinateCubic n) (t : ℝ) (C : Fin n → ℂ)
    (f : SchwartzMap (Coord n) ℂ) : Osc n :=
  ∑ i, C i • coordL2 (cubicLowerDifference B t i f)

theorem cubicLowerRow_ae (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (C : Fin n → ℂ) (f : SchwartzMap (Coord n) ℂ) :
    ∀ᵐ x ∂(volume : Measure (Coord n)), cubicLowerRow B t C f x =
      phaseAt B t x * wickNumberSymbol 1 (cubicDerivativeKernel B t C) x * f x := by
  let g : SchwartzMap (Coord n) ℂ := ∑ i, C i • cubicLowerDifference B t i f
  have hg : coordL2 g = cubicLowerRow B t C f := by
    change (SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume) (∑ i, C i • _) = _
    simp only [map_sum, map_smul, SchwartzMap.toLpCLM_apply, cubicLowerRow]
  rw [← hg]
  filter_upwards [g.coeFn_toLp 2 volume] with x hx
  rw [hx, cubicDerivativeKernel_symbol]
  simp only [g, sum_apply, smul_apply, cubicLowerDifference_apply B hB, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The weighted derivative errors retain the full contracted kernels. The
constant is uniform in the number of retained coordinates and output rows. -/
theorem cubicLowerRows_bound {ι : Type*} [Fintype ι] (B : CoordinateCubic n)
    (hB : CubicSymmetric B) (t : ℝ) (C : ι → Fin n → ℂ)
    (f : SchwartzMap (Coord n) ℂ) :
    ∑ j, ‖cubicLowerRow B t (C j) f‖ ^ 2 ≤
      36 * (∑ j, wickKernelSq (cubicDerivativeKernel B t (C j))) *
        ‖coordL2 f + coordL2 (numberAction f)‖ ^ 2 := by
  let u : (numberOp one_pos (coordinateId n) 1).domain :=
    ⟨coordL2 f, (coordinateSchwartz_numberGraph f).choose⟩
  let K (j : ι) := cubicDerivativeKernel B t (C j)
  have hu : numberOp one_pos (coordinateId n) 1 u = coordL2 f + coordL2 (numberAction f) :=
    (coordinateSchwartz_numberGraph f).choose_spec
  have hn (j : ι) : ‖cubicLowerRow B t (C j) f‖ =
      ‖wickNumberOp one_pos (coordinateId n) (K j) u‖ := by
    let y : Osc n := wickNumberOp one_pos (coordinateId n) (K j) u
    change ‖cubicLowerRow B t (C j) f‖ = ‖y‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [cubicLowerRow_ae B hB t (C j) f,
      wickNumber_multiplier one_pos (coordinateId n) (K j)
        (cubicDerivativeKernel_symm B hB t (C j)) u,
      f.coeFn_toLp 2 volume] with x hx hk hf
    change y x = wickNumberSymbol 1 (K j) x * (coordL2 f) x at hk
    rw [hx, hk, hf, mul_assoc, norm_mul, phaseAt, waveNorm, one_mul]
  calc
    _ = ∑ j, ‖wickNumberOp one_pos (coordinateId n) (K j) u‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ => r ^ 2) (hn j)
    _ ≤ 36 * (∑ j, wickKernelSq (K j)) * ‖numberOp one_pos (coordinateId n) 1 u‖ ^ 2 :=
      wickNumber_rows_bound one_pos (coordinateId n) K u
    _ = _ := by rw [hu]; rfl

/-- The same bound expressed using any witness of the maximal spectral graph. -/
theorem cubicLowerRows_bound_of_graph {ι : Type*} [Fintype ι] (B : CoordinateCubic n)
    (hB : CubicSymmetric B) (t : ℝ) (C : ι → Fin n → ℂ)
    (f : SchwartzMap (Coord n) ℂ) {w : Osc n}
    (hw : Graph (numberOp one_pos (coordinateId n) 1) (coordL2 f) w) :
    ∑ j, ‖cubicLowerRow B t (C j) f‖ ^ 2 ≤
      36 * (∑ j, wickKernelSq (cubicDerivativeKernel B t (C j))) * ‖w‖ ^ 2 := by
  have he := graphUnique hw (coordinateSchwartz_numberGraph f)
  rw [he]
  exact cubicLowerRows_bound B hB t C f

end QG.Scalar.Laboratory
