import QG.Scalar.Geometry.Normalization.PriorGaussianPureBlocks
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The finite-dimensional uncertainty inequality follows from positivity
of the Weyl kernel on a zero column and scaled coordinate labels. -/

noncomputable section

open Filter Matrix Set
open scoped ComplexOrder Topology

namespace QG.Scalar.Geometry.PriorGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian Weyl exponent in phase-space coordinates, in vacuum units. -/
def gaussianWeylExponent (Q J : Matrix ι ι ℝ) (s t : ι → ℝ) : ℂ :=
  Complex.I * (↑(s ⬝ᵥ J *ᵥ t) : ℂ) - (↑((t - s) ⬝ᵥ Q *ᵥ (t - s)) : ℂ) / 2

/-- The matrix of Gaussian Weyl kernel entries for a family of labels. -/
def gaussianWeylKernel {κ : Type*} (Q J : Matrix ι ι ℝ) (z : κ → ι → ℝ) : Matrix κ κ ℂ :=
  Matrix.of fun i j => Complex.exp (gaussianWeylExponent Q J (z i) (z j))

private def coordinateLabels : Option ι → ι → ℝ := fun i => i.elim 0 fun j => Pi.single j 1

private def differenceColumns : Matrix (Option ι) ι ℂ :=
  Matrix.of fun k j => (Pi.single (some j) 1 - Pi.single none 1 : Option ι → ℂ) k

private theorem differenceColumns_entry (M : Matrix (Option ι) (Option ι) ℂ) (i j : ι) :
    (differenceColumnsᴴ * M * differenceColumns : Matrix ι ι ℂ) i j =
      M (some i) (some j) - M (some i) none - (M none (some j) - M none none) := by
  have hrow : (fun k => (differenceColumnsᴴ : Matrix ι (Option ι) ℂ) i k) =
      Pi.single (some i) 1 - Pi.single none 1 := by
    funext k
    simp [differenceColumns, Matrix.conjTranspose_apply, Pi.single_apply]
  have hcol : (fun k => (differenceColumns : Matrix (Option ι) ι ℂ) k j) =
      Pi.single (some j) 1 - Pi.single none 1 := rfl
  rw [Matrix.mul_assoc]
  change (fun k => differenceColumnsᴴ i k) ⬝ᵥ
    (fun k => (M * differenceColumns : Matrix (Option ι) ι ℂ) k j) = _
  rw [hrow, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
  have h (k : Option ι) : (M * differenceColumns : Matrix (Option ι) ι ℂ) k j =
      M k (some j) - M k none := by
    change (fun l => M k l) ⬝ᵥ (fun l => differenceColumns l j) = _
    rw [hcol, dotProduct_sub, dotProduct_single_one, dotProduct_single_one]
  rw [h, h]

omit [DecidableEq ι] in
private theorem gaussianWeylExponent_scale (Q J : Matrix ι ι ℝ) (s t : ι → ℝ) (r : ℝ) :
    gaussianWeylExponent Q J (r • s) (r • t) = (↑(r ^ 2) : ℂ) * gaussianWeylExponent Q J s t := by
  simp only [gaussianWeylExponent, ← smul_sub, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

omit [DecidableEq ι] in
private theorem gaussianWeylExponent_center (Q J : Matrix ι ι ℝ) (hQ : Qᵀ = Q) (s t : ι → ℝ) :
    gaussianWeylExponent Q J s t - gaussianWeylExponent Q J s 0 -
        (gaussianWeylExponent Q J 0 t - gaussianWeylExponent Q J 0 0) =
      (↑(s ⬝ᵥ Q *ᵥ t) : ℂ) + Complex.I * (↑(s ⬝ᵥ J *ᵥ t) : ℂ) := by
  have hCross := dotProduct_transpose_mulVec Q s t
  rw [hQ] at hCross
  simp only [gaussianWeylExponent, mulVec_sub, sub_dotProduct, dotProduct_sub, zero_sub,
    mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, sub_zero, mulVec_zero, dotProduct_zero,
    zero_dotProduct, Complex.ofReal_sub, Complex.ofReal_zero, mul_zero, zero_div, hCross]
  ring

private theorem tendsto_centered_exponential (a b c d : ℂ) :
    Tendsto (fun t : ℝ => (↑t : ℂ)⁻¹ *
      (Complex.exp ((↑t : ℂ) * a) - Complex.exp ((↑t : ℂ) * b) -
        (Complex.exp ((↑t : ℂ) * c) - Complex.exp ((↑t : ℂ) * d))))
      (𝓝[>] (0 : ℝ)) (𝓝 (a - b - (c - d))) := by
  have hDeriv (w : ℂ) : HasDerivAt (fun x : ℂ => Complex.exp (x * w)) w 0 := by
    simpa only [zero_mul, Complex.exp_zero, one_mul, Function.comp_def] using
      (Complex.hasDerivAt_exp ((0 : ℂ) * w)).comp 0 (hasDerivAt_mul_const w)
  have hCast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.continuousWithinAt
      simpa only [Complex.ofReal_zero] using h
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      change (t : ℂ) ≠ 0
      exact_mod_cast (show t ≠ 0 from ne_of_gt ht)
  simpa only [Function.comp_def, Pi.sub_apply, zero_add, zero_mul, Complex.exp_zero, sub_self, sub_zero,
    smul_eq_mul] using
    (((hDeriv a).sub (hDeriv b)).sub ((hDeriv c).sub (hDeriv d))).tendsto_slope_zero.comp hCast

/-- Kernel positivity on all finite families implies the uncertainty
inequality. The zero label and the coordinate family already suffice. -/
theorem covariance_uncertainty_of_weylKernel {Q J : Matrix ι ι ℝ} (hQ : Qᵀ = Q)
    (hKernel : ∀ z : Option ι → ι → ℝ, (gaussianWeylKernel Q J z).PosSemidef) :
    (complexify Q + Complex.I • complexify J).PosSemidef := by
  let scaledKernel (t : ℝ) : Matrix (Option ι) (Option ι) ℂ := Matrix.of fun i j =>
    Complex.exp ((↑t : ℂ) * gaussianWeylExponent Q J (coordinateLabels i) (coordinateLabels j))
  let rescaled (t : ℝ) : Matrix ι ι ℂ :=
    t⁻¹ • (differenceColumnsᴴ * scaledKernel t * differenceColumns)
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (rescaled t).PosSemidef := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    have hMatch : scaledKernel t = gaussianWeylKernel Q J (fun i => Real.sqrt t • coordinateLabels i) := by
      ext i j
      change Complex.exp ((↑t : ℂ) * gaussianWeylExponent Q J (coordinateLabels i) (coordinateLabels j)) =
        Complex.exp (gaussianWeylExponent Q J (Real.sqrt t • coordinateLabels i) (Real.sqrt t • coordinateLabels j))
      rw [gaussianWeylExponent_scale, Real.sq_sqrt (le_of_lt ht)]
    have h := (hKernel (fun i => Real.sqrt t • coordinateLabels i)).conjTranspose_mul_mul_same
      (differenceColumns : Matrix (Option ι) ι ℂ)
    exact (hMatch.symm ▸ h).smul (inv_nonneg.mpr (le_of_lt ht))
  have hLim : Tendsto rescaled (𝓝[>] (0 : ℝ)) (𝓝 (complexify Q + Complex.I • complexify J)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let a := gaussianWeylExponent Q J (coordinateLabels (some i)) (coordinateLabels (some j))
    let b := gaussianWeylExponent Q J (coordinateLabels (some i)) (coordinateLabels none)
    let c := gaussianWeylExponent Q J (coordinateLabels none) (coordinateLabels (some j))
    let d := gaussianWeylExponent Q J (coordinateLabels none) (coordinateLabels none)
    have hEntry : a - b - (c - d) = (complexify Q + Complex.I • complexify J) i j := by
      have hPolar := gaussianWeylExponent_center Q J hQ (Pi.single i 1) (Pi.single j 1)
      change _ = (Q i j : ℂ) + Complex.I * (J i j : ℂ)
      simpa only [coordinateLabels, a, b, c, d, Option.elim_some, Option.elim_none,
        mulVec_single_one, single_one_dotProduct, Matrix.col, transpose_apply] using hPolar
    rw [← hEntry]
    apply (tendsto_centered_exponential a b c d).congr'
    filter_upwards with t
    change _ = (t⁻¹ • (differenceColumnsᴴ * scaledKernel t * differenceColumns) : Matrix ι ι ℂ) i j
    rw [Matrix.smul_apply, differenceColumns_entry]
    simp only [scaledKernel, Matrix.of_apply, Complex.real_smul, Complex.ofReal_inv, a, b, c, d]
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hLim hPos

/-- The uncertainty inequality in the standard position–momentum block
coordinates consumed by the lower shear decomposition. -/
theorem positionMomentum_uncertainty_of_weylKernel {Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hQ : Qᵀ = Q)
    (hKernel : ∀ z : Option (ι ⊕ ι) → (ι ⊕ ι) → ℝ,
      (gaussianWeylKernel Q positionMomentumJ z).PosSemidef) :
    (complexify Q + Complex.I • complexify positionMomentumJ).PosSemidef :=
  covariance_uncertainty_of_weylKernel hQ hKernel

end QG.Scalar.Geometry.PriorGaussian
