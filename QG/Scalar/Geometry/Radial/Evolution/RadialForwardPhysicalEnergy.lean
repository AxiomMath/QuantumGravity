import QG.Scalar.Geometry.Radial.Evolution.RadialForwardEnergyComparison
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardWeakSlope
import QG.Scalar.Fields.Reconstruction.WaveEnergyEstimate

/-! Forced signed energy on the spatially symmetrized rows. The source
is a squared physical norm. All spatial pairings use Lebesgue measure. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Fields

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

private def rowEnergy {ι : Type*} [Fintype ι] (U : ι → SpatialL2) : ℝ :=
  ∑ i, ‖U i‖ ^ 2

set_option maxHeartbeats 1750000 in
/-- The same principal coefficient estimate works in both time directions
and retains the forcing at its own order of differentiation. -/
theorem radial_forward_energy_of_symmetric_rows
    {ι : Type*} [Fintype ι] {m : ℕ} {T μ M B N L : ℝ}
    (hμ : 0 < μ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (u : ℝ → Amp) (source : ℝ → ℝ)
    (Q : ℝ → Axis → Space3 → Matrix ι ι ℝ)
    (f : ℝ → ι → Function3) (U V R : ℝ → ι → SpatialL2)
    (hSource : ∀ s ∈ Icc (-T) T, 0 ≤ source s)
    (hSymm : ∀ s ∈ Icc (-T) T, ∀ k x, (Q s k x).IsSymm)
    (hCoeff : ∀ s ∈ Icc (-T) T, ∀ k i j,
      ContDiff ℝ 1 (fun x => Q s k x i j) ∧ (∀ x, ‖Q s k x i j‖ ≤ B) ∧
        ∀ x, ‖partialD (fun y => Q s k y i j) k x‖ ≤ N)
    (hPath : ∀ s ∈ Icc (-T) T, ∀ i,
      RadialForwardWeakSlope (fun t => U t i) (V s i) s ∧ ⇑(U s i) =ᵐ[volume] f s i)
    (hSpatial : ∀ s ∈ Icc (-T) T, ∀ i,
      ContDiff ℝ 1 (f s i) ∧ ∀ k, MemLp (partialD (f s i) k) 2 volume)
    (hEquation : ∀ s ∈ Icc (-T) T, ∀ i, ⇑(V s i) =ᵐ[volume] fun x =>
      R s i x + ∑ k, ∑ j, Q s k x i j * partialD (f s j) k x)
    (hRemainder : ∀ s ∈ Icc (-T) T, rowEnergy (R s) ≤ L * rowEnergy (U s) + L * source s)
    (hNorm : ∀ s ∈ Icc (-T) T,
      μ * xNorm m (u s) ^ 2 ≤ rowEnergy (U s) ∧ rowEnergy (U s) ≤ M * xNorm m (u s) ^ 2) :
    RadialForwardEnergyOn m T (1 + μ⁻¹ + M + 3 * (N * (Fintype.card ι : ℝ) ^ 2) + L)
      u (fun s => rowEnergy (U s)) source := by
  let D := 1 + 3 * (N * (Fintype.card ι : ℝ) ^ 2)
  let K := 1 + μ⁻¹ + M + 3 * (N * (Fintype.card ι : ℝ) ^ 2) + L
  have hInv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  have hCoeffNonneg : 0 ≤ 3 * (N * (Fintype.card ι : ℝ) ^ 2) := by positivity
  have hKInv : μ⁻¹ ≤ K := by dsimp only [K]; linarith
  have hKM : M ≤ K := by dsimp only [K]; linarith
  have hKD : D + L ≤ K := by dsimp only [D, K]; linarith
  have hKL : L ≤ K := by dsimp only [K]; linarith
  have hE (s : ℝ) : 0 ≤ rowEnergy (U s) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro s hs
    refine ⟨hE s, ?_, (hNorm s hs).2.trans (mul_le_mul_of_nonneg_right hKM (sq_nonneg _))⟩
    calc
      xNorm m (u s) ^ 2 = μ⁻¹ * (μ * xNorm m (u s) ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
      _ ≤ μ⁻¹ * rowEnergy (U s) := mul_le_mul_of_nonneg_left (hNorm s hs).1 hInv
      _ ≤ K * rowEnergy (U s) := mul_le_mul_of_nonneg_right hKInv (hE s)
  · intro s hs
    have hDiff (k i j) := (hCoeff s hs k i j).1
    have hBound (k i j x) := (hCoeff s hs k i j).2.1 x
    have hGrad (k i j x) := (hCoeff s hs k i j).2.2 x
    have hU (i) := (hPath s hs i).2
    let affine (t : ℝ) (i : ι) := U s i + (t-s) • V s i
    have hAffine₀ : affine s = U s := by funext i; simp [affine]
    have hAffine (i : ι) : HasDerivAt (fun t => affine t i) (V s i) s := by
      simpa only [affine,one_smul] using
        ((((hasDerivAt_id' s).sub_const s).smul_const (V s i)).const_add (U s i))
    have hSpatialDeriv := symmetricWave_energy_derivative (Q s) (f s) affine (V s) (R s) s B N
      hAffine (by rw [hAffine₀]; exact hU) (hEquation s hs) (hSymm s hs)
      hDiff (fun i => (hSpatial s hs i).1) (fun i k => (hSpatial s hs i).2 k) hBound hGrad
    have hAffineDeriv := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hAffine i).norm_sq)
    have he := hAffineDeriv.unique hSpatialDeriv
    rw [hAffine₀] at he
    have hMain := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hPath s hs i).1.norm_sq)
    have hder := hMain.congr_deriv he
    change HasDerivAt (fun t => rowEnergy (U t)) _ s at hder
    refine ⟨hder.congr_deriv hder.deriv.symm, ?_⟩
    rw [hder.deriv, abs_le]
    have hUpper := symmetricWave_rate_upper (Q s) (f s) (U s) (R s) hN hDiff hGrad hU
    have hNeg (k i j : _) (x : Space3) :
        partialD (fun y => (-Q s k y) i j) k x = -partialD (fun y => Q s k y i j) k x := by
      change fderiv ℝ (fun y => -(Q s k y i j)) x (axis k) = _
      simp [partialD]
    have hLower := symmetricWave_rate_upper (fun k x => -Q s k x) (f s) (U s) (-R s) hN
      (fun k i j => (hDiff k i j).neg)
      (fun k i j x => by rw [hNeg, norm_neg]; exact hGrad k i j x) hU
    simp only [Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib, norm_neg] at hLower
    simp_rw [hNeg, neg_mul, Finset.sum_neg_distrib, integral_neg] at hLower
    rw [Finset.sum_neg_distrib] at hLower
    have hLimit : D * rowEnergy (U s) + rowEnergy (R s) ≤ K * rowEnergy (U s) + K * source s := by
      calc
        _ ≤ D * rowEnergy (U s) + (L * rowEnergy (U s) + L * source s) :=
          add_le_add_right (hRemainder s hs) _
        _ = (D + L) * rowEnergy (U s) + L * source s := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hKD (hE s))
          (mul_le_mul_of_nonneg_right hKL (hSource s hs))
    dsimp only [D, rowEnergy] at hLimit
    change -(K * rowEnergy (U s) + K * source s) ≤ _ ∧
      _ ≤ K * rowEnergy (U s) + K * source s
    dsimp only [rowEnergy]
    constructor <;> linarith only [hUpper, hLower, hLimit]

end QG.Scalar.Geometry.Dirichlet
