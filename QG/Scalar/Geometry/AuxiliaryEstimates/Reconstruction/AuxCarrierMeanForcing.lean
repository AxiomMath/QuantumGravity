import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierPhaseMean
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

/-! Removing the longitudinal angular derivative in the actual mean
forcing for the divided Einstein–scalar equation. -/

noncomputable section
open MeasureTheory QG.ScalarModel
open scoped Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The variable part of the shipped divided principal coefficient. -/
def reducedPrincipalPerturbation (z : ReducedComponent → ℝ) (a : Axis) (b : Index) : ℝ :=
  reducedPrincipal z a b - reducedPrincipal 0 a b

/-- The reduced equation with its flat wave part moved to the left. -/
def reducedFlatForcing (c : Constants) (z : ReducedComponent → ℝ) (j : ReducedComponent)
    (w : ReducedRate → ℝ) (m : Axis → Index → ℝ) : ℝ :=
  reducedAcceleration c z j w m - ∑ a, m a a.succ

theorem reducedFlatForcing_eq (c : Constants) (z : ReducedComponent → ℝ) (j : ReducedComponent)
    (w : ReducedRate → ℝ) (m : Axis → Index → ℝ) :
    reducedFlatForcing c z j w m =
      (∑ a, ∑ b, reducedPrincipalPerturbation z a b * m a b) +
        ∑ i, ∑ k, reducedQuadratic c z j i k * (w i * w k) := by
  simp only [reducedFlatForcing, reducedAcceleration, reducedPrincipalPerturbation, sub_mul,
    Finset.sum_sub_distrib, reducedPrincipal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem reducedFlatForcing_lifted (c : Constants) (z : ReducedComponent → ℝ)
    (j : ReducedComponent) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ)
    (Q : ℝ) (dw : Index → ℝ) :
    reducedFlatForcing c z j w (fun a b => m a b + if a = 2 then Q * dw b else 0) =
      reducedFlatForcing c z j w m +
        ∑ b, reducedPrincipalPerturbation z 2 b * (Q * dw b) := by
  rw [reducedFlatForcing_eq, reducedFlatForcing_eq]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_comm (f := fun a b => if a = 2 then
    reducedPrincipalPerturbation z a b * (Q * dw b) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The real forcing density after angular integration by parts. The
ordinary configuration gradient is supplied separately from the
physical longitudinal gradient in the rate. -/
def reducedMeanForcingDensity (c : Constants) (z : ReducedComponent → ℝ) (j : ReducedComponent)
    (w : ReducedRate → ℝ) (m : Axis → Index → ℝ) (xz : ReducedComponent → ℝ) : ℝ :=
  reducedFlatForcing c z j w m -
    ∑ b, fderiv ℝ (fun y => reducedPrincipalPerturbation y 2 b) z
      (fun k => w (((2 : Axis).succ), k) - xz k) * w (b, j)

private theorem carrierPhaseMean_sum {ι : Type*} (S : Finset ι) (P : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume 0 P) :
    carrierPhaseMean P (fun θ => ∑ i ∈ S, f i θ) = ∑ i ∈ S, carrierPhaseMean P (f i) := by
  simp only [carrierPhaseMean, intervalIntegral.integral_finsetSum hf, Finset.sum_div]

private theorem carrierPhaseMean_sub (P : ℝ) (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 P) (hg : IntervalIntegrable g volume 0 P) :
    carrierPhaseMean P (fun θ => f θ - g θ) = carrierPhaseMean P f - carrierPhaseMean P g := by
  rw [carrierPhaseMean, intervalIntegral.integral_sub hf hg, sub_div]
  rfl

/-- In the angular mean the longitudinal derivative falls on the
coefficient. The chain rule and gradient compatibility then replace
the explicit carrier factor by the physical gradient minus the ordinary
longitudinal gradient of the configuration. -/
theorem carrierPhaseMean_reducedFlatForcing (c : Constants) (j : ReducedComponent) (P Q : ℝ)
    (z dz xz : ℝ → ReducedComponent → ℝ) (w : ℝ → ReducedRate → ℝ)
    (m : ℝ → Axis → Index → ℝ) (dw : ℝ → Index → ℝ)
    (hzper : Function.Periodic z P) (hwper : Function.Periodic w P)
    (hz : ∀ θ, HasDerivAt z (dz θ) θ)
    (hw : ∀ θ b, HasDerivAt (fun φ => w φ (b, j)) (dw θ b) θ)
    (hcompat : ∀ θ k, Q * dz θ k = w θ (((2 : Axis).succ), k) - xz θ k)
    (hDiff : ∀ θ b, DifferentiableAt ℝ (fun y => reducedPrincipalPerturbation y 2 b) (z θ))
    (hdiffint : ∀ b, IntervalIntegrable (fun θ => fderiv ℝ
      (fun y => reducedPrincipalPerturbation y 2 b) (z θ) (dz θ)) volume 0 P)
    (hdwint : ∀ b, IntervalIntegrable (fun θ => dw θ b) volume 0 P)
    (hbase : IntervalIntegrable (fun θ => reducedFlatForcing c (z θ) j (w θ) (m θ)) volume 0 P) :
    carrierPhaseMean P (fun θ => reducedFlatForcing c (z θ) j (w θ)
      (fun a b => m θ a b + if a = 2 then Q * dw θ b else 0)) =
    carrierPhaseMean P (fun θ => reducedMeanForcingDensity c (z θ) j (w θ) (m θ) (xz θ)) := by
  let base θ := reducedFlatForcing c (z θ) j (w θ) (m θ)
  let A (b : Index) θ := reducedPrincipalPerturbation (z θ) 2 b
  let dA (b : Index) θ := fderiv ℝ (fun y => reducedPrincipalPerturbation y 2 b) (z θ) (dz θ)
  let Z (b : Index) θ := w θ (b, j)
  let F (b : Index) θ := A b θ * (Q * dw θ b)
  let H (b : Index) θ := (Q * dA b θ) * Z b θ
  have hA b θ : HasDerivAt (A b) (dA b θ) θ :=
    (hDiff θ b).hasFDerivAt.comp_hasDerivAt θ (hz θ)
  have hAcont b : Continuous (A b) :=
    continuous_iff_continuousAt.mpr fun θ => (hA b θ).continuousAt
  have hZcont b : Continuous (Z b) :=
    continuous_iff_continuousAt.mpr fun θ => (hw θ b).continuousAt
  have hFi b : IntervalIntegrable (F b) volume 0 P :=
    ((hdwint b).const_mul Q).continuousOn_mul (hAcont b).continuousOn
  have hHi b : IntervalIntegrable (H b) volume 0 P :=
    ((hdiffint b).const_mul Q).mul_continuousOn (hZcont b).continuousOn
  have hp b : carrierPhaseMean P (F b) = -carrierPhaseMean P (H b) := by
    apply carrierPhaseMean_mul_deriv P Q (fun θ => by simp [A, hzper θ])
      (fun θ => by simp [hwper θ]) (hA b) (fun θ => hw θ b) (hdiffint b) (hdwint b)
  have hrewrite θ b : H b θ = fderiv ℝ (fun y => reducedPrincipalPerturbation y 2 b) (z θ)
      (fun k => w θ (((2 : Axis).succ), k) - xz θ k) * w θ (b, j) := by
    have hθ : Q • dz θ = fun k => w θ (((2 : Axis).succ), k) - xz θ k := funext (hcompat θ)
    simp only [H, dA, Z, ← smul_eq_mul (a := Q), ← map_smul, hθ]
  simp_rw [reducedFlatForcing_lifted, reducedMeanForcingDensity, ← hrewrite]
  have hsumF : IntervalIntegrable (fun θ => ∑ b, F b θ) volume 0 P :=
    IntervalIntegrable.sum Finset.univ fun b _ => hFi b
  have hsumH : IntervalIntegrable (fun θ => ∑ b, H b θ) volume 0 P :=
    IntervalIntegrable.sum Finset.univ fun b _ => hHi b
  change carrierPhaseMean P (fun θ => base θ + ∑ b, F b θ) =
    carrierPhaseMean P (fun θ => base θ - ∑ b, H b θ)
  rw [carrierPhaseMean_sub P base _ hbase hsumH]
  have hadd : carrierPhaseMean P (fun θ => base θ + ∑ b, F b θ) =
      carrierPhaseMean P base + carrierPhaseMean P (fun θ => ∑ b, F b θ) := by
    unfold carrierPhaseMean
    have he := intervalIntegral.integral_add hbase hsumF
    change (∫ θ in 0..P, base θ + ∑ b, F b θ) = _ at he
    rw [he, add_div]
  rw [hadd, carrierPhaseMean_sum Finset.univ P F (fun b _ => hFi b),
    carrierPhaseMean_sum Finset.univ P H (fun b _ => hHi b)]
  simp only [hp, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Pointwise price after cancellation of the angular term, in the
usual operator norm for the coefficient derivative. The only
differentiated rate on the right is the ordinary spatial jet. -/
theorem abs_reducedMeanForcingDensity_le (c : Constants) (z : ReducedComponent → ℝ)
    (j : ReducedComponent) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ)
    (xz : ReducedComponent → ℝ) {A B D G W L : ℝ}
    (hA : ∀ a b, |reducedPrincipalPerturbation z a b| ≤ A)
    (hB : ∀ i k, |reducedQuadratic c z j i k| ≤ B)
    (hD : ∀ b, ‖fderiv ℝ (fun y => reducedPrincipalPerturbation y 2 b) z‖ ≤ D)
    (hG : ∀ k, |w k| ≤ G) (hW : ∀ a b, |m a b| ≤ W)
    (hL : ‖fun k => w (((2 : Axis).succ), k) - xz k‖ ≤ L) :
    |reducedMeanForcingDensity c z j w m xz| ≤ 12 * (A * W) + 4624 * (B * G ^ 2) + 4 * (D * L * G) := by
  let V (k : ReducedComponent) := w (((2 : Axis).succ), k) - xz k
  have hG₀ := (abs_nonneg _).trans (hG (0, .inr ()))
  have hL₀ := (norm_nonneg _).trans hL
  have hprincipal a b : |reducedPrincipalPerturbation z a b * m a b| ≤ A * W := by
    rw [abs_mul]
    exact mul_le_mul (hA a b) (hW a b) (abs_nonneg _) ((abs_nonneg _).trans (hA a b))
  have hquad i k : |reducedQuadratic c z j i k * (w i * w k)| ≤ B * G ^ 2 := by
    rw [abs_mul, abs_mul, pow_two]
    exact mul_le_mul (hB i k) (mul_le_mul (hG i) (hG k) (abs_nonneg _) hG₀)
      (by positivity) ((abs_nonneg _).trans (hB i k))
  have hangular b : |fderiv ℝ (fun y => reducedPrincipalPerturbation y 2 b) z V * w (b, j)| ≤
      D * L * G := by
    let d := fderiv ℝ (fun y => reducedPrincipalPerturbation y 2 b) z
    have h1 : ‖d V‖ ≤ D * L := (d.le_opNorm _).trans
      (mul_le_mul (hD b) hL (norm_nonneg _) ((norm_nonneg _).trans (hD b)))
    rw [abs_mul, ← Real.norm_eq_abs (d V)]
    exact mul_le_mul h1 (hG _) (abs_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hD b)) hL₀)
  unfold reducedMeanForcingDensity
  rw [reducedFlatForcing_eq]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hprincipal a b))).trans ?_
    norm_num [Axis, Index, Finset.sum_const, nsmul_eq_mul]
    ring_nf
    exact le_refl _
  · refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hquad i k))).trans ?_
    norm_num [ReducedRate, ReducedComponent, Axis, Index, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_sum]
    ring_nf
    exact le_refl _
  · refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => hangular b)).trans ?_
    norm_num [Index, Finset.sum_const, nsmul_eq_mul]

/-- Bounds on the actual perturbations give the quadratic mean source
price. All constants are independent of the frequency and phase. -/
theorem abs_reducedMeanForcingDensity_le_weakScale (c : Constants) (z : ReducedComponent → ℝ)
    (j : ReducedComponent) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ)
    (xz : ReducedComponent → ℝ) {μ K W : ℝ} (hμ : 0 ≤ μ) (hK : 0 ≤ K) (hW₀ : 0 ≤ W)
    (hA : ∀ a b, |reducedPrincipalPerturbation z a b| ≤ K * μ)
    (hB : ∀ i k, |reducedQuadratic c z j i k| ≤ K)
    (hD : ∀ b, ‖fderiv ℝ (fun y => reducedPrincipalPerturbation y 2 b) z‖ ≤ K)
    (hG : ∀ k, |w k| ≤ K * μ) (hW : ∀ a b, |m a b| ≤ W)
    (hL : ‖fun k => w (((2 : Axis).succ), k) - xz k‖ ≤ K * μ) :
    |reducedMeanForcingDensity c z j w m xz| ≤ (12 * K + 4628 * K ^ 3) * (μ ^ 2 + μ * W) := by
  apply (abs_reducedMeanForcingDensity_le c z j w m xz hA hB hD hG hW hL).trans
  have h1 : 0 ≤ 12 * K * μ ^ 2 := by positivity
  have h2 : 0 ≤ 4628 * K ^ 3 * (μ * W) := by positivity
  linarith only [h1, h2]

end QG.Scalar.Geometry.AuxiliaryPrice
