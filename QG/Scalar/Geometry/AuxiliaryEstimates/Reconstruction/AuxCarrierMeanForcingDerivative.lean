import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanForcing
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! First ordinary derivatives of the actual mean forcing density. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The first ordinary derivative of the forcing after phase integration
by parts. The derivative of the principal coefficient acts on the
ordinary rate jet, and the second coefficient derivative acts on the
difference between the physical and ordinary longitudinal gradients. -/
theorem hasDerivAt_reducedMeanForcingDensity (c : Constants) (j : ReducedComponent) (x : ℝ)
    (z xz : ℝ → ReducedComponent → ℝ) (w : ℝ → ReducedRate → ℝ)
    (m : ℝ → Axis → Index → ℝ)
    (a' : Axis → Index → ℝ) (b' : ReducedRate → ReducedRate → ℝ)
    (d' : Index → (ReducedComponent → ℝ) →L[ℝ] ℝ)
    (w' : ReducedRate → ℝ) (m' : Axis → Index → ℝ) (v' : ReducedComponent → ℝ)
    (hA : ∀ i b, HasDerivAt (fun y => reducedPrincipalPerturbation (z y) i b) (a' i b) x)
    (hB : ∀ i k, HasDerivAt (fun y => reducedQuadratic c (z y) j i k) (b' i k) x)
    (hD : ∀ b, HasDerivAt (fun y => fderiv ℝ
      (fun q => reducedPrincipalPerturbation q 2 b) (z y)) (d' b) x)
    (hW : ∀ k, HasDerivAt (fun y => w y k) (w' k) x)
    (hM : ∀ i b, HasDerivAt (fun y => m y i b) (m' i b) x)
    (hV : HasDerivAt (fun y k => w y (((2 : Axis).succ), k) - xz y k) v' x) :
    let V k := w x (((2 : Axis).succ), k) - xz x k
    let D b := fderiv ℝ (fun q => reducedPrincipalPerturbation q 2 b) (z x)
    HasDerivAt (fun y => reducedMeanForcingDensity c (z y) j (w y) (m y) (xz y))
      ((∑ i : Axis, ∑ b : Index, (a' i b * m x i b + reducedPrincipalPerturbation (z x) i b * m' i b)) +
        (∑ i : ReducedRate, ∑ k : ReducedRate, (b' i k * (w x i * w x k) +
          reducedQuadratic c (z x) j i k * (w' i * w x k + w x i * w' k))) -
        (∑ b : Index, ((d' b V + D b v') * w x (b, j) + D b V * w' (b, j)))) x := by
  simp only [reducedMeanForcingDensity, reducedFlatForcing_eq]
  have hp := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => (hA i b).mul (hM i b)
  have hq := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hB i k).mul ((hW i).mul (hW k))
  have hl := HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
    ((hD b).clm_apply hV).mul (hW (b, j))
  exact (hp.add hq).sub hl

/-- The first ordinary derivative retains the quadratic mean price under
the product bounds of the low-order bootstrap. The explicit hypothesis
on the second jet is its product with the small principal perturbation. -/
theorem abs_reducedMeanForcingDensity_spatial_le (c : Constants)
    (z xz : ReducedComponent → ℝ) (j : ReducedComponent) (w : ReducedRate → ℝ)
    (m : Axis → Index → ℝ)
    (a' : Axis → Index → ℝ) (b' : ReducedRate → ReducedRate → ℝ)
    (d' : Index → (ReducedComponent → ℝ) →L[ℝ] ℝ)
    (w' : ReducedRate → ℝ) (m' : Axis → Index → ℝ) (v' : ReducedComponent → ℝ)
    {μ K W : ℝ} (hμ : 0 ≤ μ) (hK : 0 ≤ K) (hW₀ : 0 ≤ W)
    (hA : ∀ i b, |a' i b| ≤ K * μ)
    (hB : ∀ i k, |reducedQuadratic c z j i k| ≤ K)
    (hB' : ∀ i k, |b' i k| ≤ K)
    (hD : ∀ b, ‖fderiv ℝ (fun q => reducedPrincipalPerturbation q 2 b) z‖ ≤ K)
    (hD' : ∀ b, ‖d' b‖ ≤ K)
    (hG : ∀ k, |w k| ≤ K * μ) (hG' : ∀ k, |w' k| ≤ W)
    (hM : ∀ i b, |m i b| ≤ W)
    (hM' : ∀ i b, |reducedPrincipalPerturbation z i b * m' i b| ≤ K * μ ^ 2)
    (hV : ‖fun k => w (((2 : Axis).succ), k) - xz k‖ ≤ K * μ) (hV' : ‖v'‖ ≤ W + K * μ) :
    let V k := w (((2 : Axis).succ), k) - xz k
    let D b := fderiv ℝ (fun q => reducedPrincipalPerturbation q 2 b) z
    |(∑ i : Axis, ∑ b : Index, (a' i b * m i b + reducedPrincipalPerturbation z i b * m' i b)) +
      (∑ i : ReducedRate, ∑ k : ReducedRate, (b' i k * (w i * w k) +
        reducedQuadratic c z j i k * (w' i * w k + w i * w' k))) -
      (∑ b : Index, ((d' b V + D b v') * w (b, j) + D b V * w' (b, j)))| ≤
      (12 * K + 4632 * K ^ 3) * μ ^ 2 + (12 * K + 9256 * K ^ 2) * (μ * W) := by
  let V k := w (((2 : Axis).succ), k) - xz k
  let D b := fderiv ℝ (fun q => reducedPrincipalPerturbation q 2 b) z
  have hKμ : 0 ≤ K * μ := by positivity
  have hP i b : |a' i b * m i b + reducedPrincipalPerturbation z i b * m' i b| ≤
      K * μ * W + K * μ ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (hM' i b))
    rw [abs_mul]
    exact mul_le_mul (hA i b) (hM i b) (abs_nonneg _) hKμ
  have hQ i k : |b' i k * (w i * w k) +
        reducedQuadratic c z j i k * (w' i * w k + w i * w' k)| ≤
      K * (K * μ * (K * μ)) + K * (W * (K * μ) + K * μ * W) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul (hB' i k) (mul_le_mul (hG i) (hG k) (abs_nonneg _) hKμ) (by positivity) hK
    · rw [abs_mul]
      refine mul_le_mul (hB i k) ((abs_add_le _ _).trans ?_) (abs_nonneg _) hK
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hG' i) (hG k) (abs_nonneg _) hW₀)
        (mul_le_mul (hG i) (hG' k) (abs_nonneg _) hKμ)
  have hLin (L : (ReducedComponent → ℝ) →L[ℝ] ℝ) (v : ReducedComponent → ℝ)
      {G : ℝ} (hL : ‖L‖ ≤ K) (hG : ‖v‖ ≤ G) :
      |L v| ≤ K * G := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm v).trans (mul_le_mul hL hG (norm_nonneg _) hK)
  have hL b : |(d' b V + D b v') * w (b, j) + D b V * w' (b, j)| ≤
      (K * (K * μ) + K * (W + K * μ)) * (K * μ) + K * (K * μ) * W := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (hLin (d' b) V (hD' b) hV)
        (hLin (D b) v' (hD b) hV'))) (hG _) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul (hLin (D b) V (hD b) hV) (hG' _) (abs_nonneg _) (by positivity)
  let P := K * μ * W + K * μ ^ 2
  let Q := K * (K * μ * (K * μ)) + K * (W * (K * μ) + K * μ * W)
  let L := (K * (K * μ) + K * (W + K * μ)) * (K * μ) + K * (K * μ) * W
  have hPsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hP i b))
  have hQsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hQ i k))
  have hLsum := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hL b)
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hPsum hQsum)) hLsum) |>.trans ?_
  change (∑ _ : Axis, ∑ _ : Index, P) + (∑ _ : ReducedRate, ∑ _ : ReducedRate, Q) +
    (∑ _ : Index, L) ≤ _
  norm_num [Finset.sum_const, nsmul_eq_mul, Axis, Index, ReducedRate, ReducedComponent,
    Fintype.card_prod, Fintype.card_sum]
  dsimp [P, Q, L]
  ring_nf
  exact le_refl _

/-- The phase mean commutes with a first ordinary derivative for
jointly continuous density and derivative. -/
theorem hasDerivAt_carrierPhaseMean (P x : ℝ) (F D : ℝ × ℝ → ℝ)
    (hF : Continuous F) (hD : Continuous D)
    (hderiv : ∀ y θ, HasDerivAt (fun t => F (t, θ)) (D (y, θ)) y) :
    HasDerivAt (fun y => carrierPhaseMean P (fun θ => F (y, θ)))
      (carrierPhaseMean P (fun θ => D (x, θ))) x := by
  have hK : IsCompact (Icc (x - 1) (x + 1) ×ˢ uIcc 0 P) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  have hN : Ioo (x - 1) (x + 1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hFc y : Continuous fun θ => F (y, θ) := hF.comp (continuous_const.prodMk continuous_id)
  have hDc y : Continuous fun θ => D (y, θ) := hD.comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (bound := fun _ => C) (F := fun y θ => F (y, θ)) (F' := fun y θ => D (y, θ)) hN
    (Eventually.of_forall fun y => (hFc y).aestronglyMeasurable)
    ((hFc x).intervalIntegrable (μ := volume) 0 P) (hDc x).aestronglyMeasurable
    (Eventually.of_forall fun θ hθ y hy =>
      hC (y, θ) ⟨⟨hy.1.le, hy.2.le⟩, uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const (Eventually.of_forall fun θ _ y _ => hderiv y θ)
  exact h.2.div_const P

end QG.Scalar.Geometry.AuxiliaryPrice
