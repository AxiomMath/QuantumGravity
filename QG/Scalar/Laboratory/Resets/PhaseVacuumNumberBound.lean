import QG.Scalar.Laboratory.Resets.PhaseVacuumNumberAction

/-! A uniform first power of the number graph on the finite phase vacuum. -/

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Recognition Boson
open private coordL2 coordinateId numberAction from QG.Scalar.Laboratory.Resets.ResetNumber
open private pVac sliceKernel from QG.Scalar.Laboratory.Resets.PhaseVacuumNumberAction
open private phaseAt cubicSchwartz coordL2_norm_sq from QG.Scalar.Laboratory.Resets.CubicPhaseNumber
open private weight_wickUp_shift weight_create_shift from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberCore

variable {n : ℕ}

private abbrev cCore := core one_pos (coordinateId n)
private abbrev cWeight (f : Occupation n → ℝ) := weight one_pos (coordinateId n) f

/-- Squared counting-measure tensor norm of the exact finite cubic. -/
def cubicCoefficientSq (B : CoordinateCubic n) : ℝ :=
  ∑ i, wickKernelSq (sliceKernel B i)

theorem cubicCoefficientSq_eq (B : CoordinateCubic n) :
    cubicCoefficientSq B = ∑ i, ∑ a, ∑ d, (B i a d)^2 := by
  simp only [cubicCoefficientSq, wickKernelSq, sliceKernel, Fintype.sum_prod_type,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem cube_mass_nonneg (B : CoordinateCubic n) : 0 ≤ cubicCoefficientSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem slice_mass_nonneg (B : CoordinateCubic n) (i : Fin n) :
    0 ≤ wickKernelSq (sliceKernel B i) :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem lowering_pVac (i : Fin n) : annihilate 1 i (pVac n) = 0 := by
  simp [unitPoly_annihilate one_pos (coordinateId n)]

private theorem wick_vac_up (K : WickKernel n) : wickQuadratic 1 K (pVac n) = wickUp 1 K (pVac n) := by
  simp [wickQuadratic, wickMixed, wickDown, LinearMap.sum_apply, Module.End.mul_apply, lowering_pVac]

private theorem weight_vac (f : ℕ → ℝ) :
    cWeight (fun m : Occupation n => f (level m)) (pVac n) = (f 0 : ℂ) • pVac n := by
  rw [weight_unitPoly, level_zero]

private theorem weight_wick_vac (f : ℕ → ℝ) (K : WickKernel n) :
    cWeight (fun m : Occupation n => f (level m)) (wickQuadratic 1 K (pVac n)) =
      (f 2 : ℂ) • wickQuadratic 1 K (pVac n) := by
  rw [wick_vac_up, weight_wickUp_shift one_pos (coordinateId n) f K,
    weight_vac (fun d => f (d + 1 + 1)), map_smul]

private theorem wick_vac_norm (K : WickKernel n) :
    ‖cCore (wickQuadratic 1 K (pVac n))‖ ≤ 6 * Real.sqrt (wickKernelSq K) := by
  have hw : cWeight (powerWeight 1) (pVac n) = pVac n := by
    rw [weight_unitPoly, powerWeight, level_zero]
    norm_num
  simpa only [hw, unitPoly_norm, mul_one] using
    wickQuadratic_core_bound one_pos (coordinateId n) K (pVac n)

private theorem double_wick_vac_norm (K : WickKernel n) :
    ‖cCore (wickQuadratic 1 K (wickQuadratic 1 K (pVac n)))‖ ≤ 108 * wickKernelSq K := by
  have hK : 0 ≤ wickKernelSq K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : cWeight (powerWeight 1) (wickQuadratic 1 K (pVac n)) =
      (3 : ℂ) • wickQuadratic 1 K (pVac n) := by
    have hlabel : powerWeight 1 = (fun m : Occupation n => 1 + (level m : ℝ)) := by
      funext m
      exact pow_one _
    rw [hlabel]
    have h := weight_wick_vac (n := n) (fun d => 1 + (d : ℝ)) K
    norm_num at h
    exact h
  calc
    _ ≤ (6 * Real.sqrt (wickKernelSq K)) * (3 * ‖cCore (wickQuadratic 1 K (pVac n))‖) := by
      simpa only [hw, map_smul, norm_smul, Complex.norm_ofNat] using
        wickQuadratic_core_bound one_pos (coordinateId n) K (wickQuadratic 1 K (pVac n))
    _ ≤ _ := by
      calc
        _ ≤ (6 * Real.sqrt (wickKernelSq K)) * (3 * (6 * Real.sqrt (wickKernelSq K))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wick_vac_norm K) (by norm_num))
            (by positivity)
        _ = _ := by
          rw [show (6 * Real.sqrt (wickKernelSq K)) * (3 * (6 * Real.sqrt (wickKernelSq K))) =
            108 * (Real.sqrt (wickKernelSq K)) ^ 2 by ring, Real.sq_sqrt hK]

private theorem raised_vac_norm (B : CoordinateCubic n) :
    ‖cCore (∑ i : Fin n, create 1 i (wickQuadratic 1 (sliceKernel B i) (pVac n)))‖ ≤
      12 * Real.sqrt (cubicCoefficientSq B) := by
  let g (i : Fin n) := wickQuadratic 1 (sliceKernel B i) (pVac n)
  let q : CorePoly n := ∑ i, create 1 i (g i)
  let u : Osc n := cCore q
  let a (i : Fin n) : ℝ := ‖cCore (annihilate 1 i q)‖
  let b (i : Fin n) : ℝ := ‖cCore (g i)‖
  have hlevel : cWeight (fun m => (level m : ℝ)) q = (3 : ℂ) • q := by
    have h (i : Fin n) : cWeight (fun m => (level m : ℝ)) (create 1 i (g i)) =
        (3 : ℂ) • create 1 i (g i) := by
      calc
        _ = create 1 i (cWeight (fun m => ((level m + 1 : ℕ) : ℝ)) (g i)) :=
          LinearMap.congr_fun (weight_create_shift one_pos (coordinateId n) (fun d => (d : ℝ)) i) (g i)
        _ = _ := by
          rw [show g i = wickQuadratic 1 (sliceKernel B i) (pVac n) from rfl,
            weight_wick_vac (fun d => ((d + 1 : ℕ) : ℝ)), map_smul]
          norm_num
    simp only [q, map_sum, h, Finset.smul_sum]
  have ha : ∑ i, a i ^ 2 = 3 * ‖u‖ ^ 2 := by
    have h := wick_weighted_lowering_sq one_pos (coordinateId n) (fun _ => 1) q
    have h3r : (3 : ℂ).re = 3 := by norm_num
    have h3i : (3 : ℂ).im = 0 := by norm_num
    simp only [weight_one, Module.End.one_apply, one_pow, mul_one, hlevel, map_smul,
      inner_smul_right, Complex.mul_re, h3r, h3i, zero_mul, sub_zero] at h
    change _ = 3 * ‖cCore q‖ ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact h
  have hb : ∑ i, b i ^ 2 ≤ 36 * cubicCoefficientSq B := by
    rw [cubicCoefficientSq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := pow_le_pow_left₀ (norm_nonneg _) (wick_vac_norm (sliceKernel B i)) 2
    simpa only [mul_pow, Real.sq_sqrt (slice_mass_nonneg B i), show (6 : ℝ)^2 = 36 by norm_num]
      using hi
  have hp : ‖u‖ ^ 2 ≤ ∑ i, a i * b i := by
    have hp' : ⟪u, u⟫_ℂ = ∑ i, ⟪cCore (annihilate 1 i q), cCore (g i)⟫_ℂ := by
      change ⟪cCore q, cCore (∑ i, create 1 i (g i))⟫_ℂ = _
      simp only [map_sum, inner_sum, ← core_annihilate_inner]
    calc
      ‖u‖ ^ 2 = ‖⟪u, u⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow]
        change _ = ‖((‖u‖ : ℝ) : ℂ)‖ ^ 2
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ _ := by
        rw [hp']
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_inner_le_norm _ _)
  have hh : (‖u‖ ^ 2) ^ 2 ≤ ‖u‖ ^ 2 * (108 * cubicCoefficientSq B) := by
    calc
      _ ≤ (∑ i, a i * b i) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hp 2
      _ ≤ (∑ i, a i ^ 2) * ∑ i, b i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ _ := by
        rw [ha, show ‖u‖ ^ 2 * (108 * cubicCoefficientSq B) =
          (3 * ‖u‖ ^ 2) * (36 * cubicCoefficientSq B) by ring]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hle : ‖u‖ ^ 2 ≤ 108 * cubicCoefficientSq B := by
    rcases (sq_nonneg ‖u‖).eq_or_lt with he | he
    · rw [← he]
      exact mul_nonneg (by norm_num) (cube_mass_nonneg B)
    · rw [pow_two] at hh
      exact le_of_mul_le_mul_left hh he
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (cube_mass_nonneg B)]
  exact hle.trans (mul_le_mul_of_nonneg_right (by norm_num) (cube_mass_nonneg B))

private theorem vacuum_output_norm (B : CoordinateCubic n) (t : ℝ) :
    ‖cCore (cubicVacuumNumberPolynomial B t)‖ ≤
      1 + 36 * |t| * Real.sqrt (cubicCoefficientSq B) + 972 * t ^ 2 * cubicCoefficientSq B := by
  let z : ℂ := 3 * Complex.I * (t : ℂ)
  let u := cCore (∑ i : Fin n, create 1 i (wickQuadratic 1 (sliceKernel B i) (pVac n)))
  let v := cCore (∑ i : Fin n, wickQuadratic 1 (sliceKernel B i)
    (wickQuadratic 1 (sliceKernel B i) (pVac n)))
  have hv : ‖v‖ ≤ 108 * cubicCoefficientSq B := by
    simp only [v, map_sum, cubicCoefficientSq, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => double_wick_vac_norm _)
  have hz : ‖z‖ = 3 * |t| := by
    simp only [z, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have h : cCore (cubicVacuumNumberPolynomial B t) = cCore (pVac n) + z • u - z ^ 2 • v := by
    simp only [cubicVacuumNumberPolynomial, map_sub, map_add, map_smul, z, u, v]
  rw [h]
  calc
    _ ≤ (‖cCore (pVac n)‖ + ‖z • u‖) + ‖z ^ 2 • v‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [unitPoly_norm, norm_smul, norm_smul, norm_pow, hz, mul_pow, sq_abs]
      have hu := raised_vac_norm B
      change ‖u‖ ≤ _ at hu
      calc
        _ ≤ (1 + (3 * |t|) * (12 * Real.sqrt (cubicCoefficientSq B))) +
            (3 ^ 2 * t ^ 2) * (108 * cubicCoefficientSq B) :=
          add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hu (by positivity)) _)
            (mul_le_mul_of_nonneg_left hv (by positivity))
        _ = _ := by ring

/-- A uniform graph bound after the first cubic phase on the normalized vacuum. -/
theorem coordinateCubicPhase_numberGraph_bound (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ) :
    ∃ w : Osc n, Graph (numberOp one_pos (coordinateId n) 1) (coordinateCubicPhase B t) w ∧
      ‖w‖ ≤ 1 + 36 * |t| * Real.sqrt (cubicCoefficientSq B) + 972 * t ^ 2 * cubicCoefficientSq B := by
  let f := cubicSchwartz B t
  let g := schwartzRealize one_pos (cubicVacuumNumberPolynomial B t)
  refine ⟨coordL2 f + coordL2 (numberAction f), coordinateSchwartz_numberGraph f, ?_⟩
  have he : coordL2 f + coordL2 (numberAction f) = coordL2 (cubicPhaseSchwartz B t g) := by
    have h := congrArg (fun k : SchwartzMap (Coord n) ℂ => coordL2 k) (cubicVacuumNumberAction B hB t)
    change (SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume) (f + numberAction f) = _ at h
    rwa [map_add] at h
  have hiso : ‖coordL2 (cubicPhaseSchwartz B t g)‖ = ‖coordL2 g‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [coordL2_norm_sq, coordL2_norm_sq]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ‖cubicPhaseSchwartz B t g x‖ ^ 2 = ‖g x‖ ^ 2
    rw [cubicPhaseSchwartz_apply, norm_mul, phaseAt, waveNorm, one_mul]
  rw [he, hiso]
  exact vacuum_output_norm B t

end QG.Scalar.Laboratory
