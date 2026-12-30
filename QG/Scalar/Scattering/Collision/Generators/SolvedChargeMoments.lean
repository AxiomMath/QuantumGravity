import QG.Scalar.Scattering.Collision.Angular.ChargeSeed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiated Stieltjes moments of the exact solved charge. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private charge_hStar_pos from QG.Scalar.Scattering.Collision.Angular.ChargeFixedPoint

private def chargeResolventMoment (p : ℝ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∫ t in Ioi 0, p t / (t + z/hStar)^(n+1)

private theorem resolventMoment_integrand_bound (p : ℝ → ℝ) (n : ℕ)
    {a z t : ℝ} (ha : 0 < a) (haz : a ≤ z) (ht : 0 < t) :
    ‖p t / (t + z/hStar)^(n+1)‖ ≤
      (a/hStar)⁻¹^n * ‖p t / (t + a/hStar)‖ := by
  let l := a/hStar
  let d := t + z/hStar
  have hl : 0 < l := div_pos ha charge_hStar_pos
  have h₀ : l ≤ d := by dsimp only [l,d]; linarith [div_le_div_of_nonneg_right haz charge_hStar_pos.le]
  have h₁ : 0 < d := hl.trans_le h₀
  have h₂ : 0 < t+l := add_pos ht hl
  have h₃ : t+l ≤ d := add_le_add_right (div_le_div_of_nonneg_right haz charge_hStar_pos.le) t
  change ‖p t / d^(n+1)‖ ≤ l⁻¹^n * ‖p t / (t+l)‖
  simp only [norm_div, norm_pow, Real.norm_of_nonneg h₁.le, Real.norm_of_nonneg h₂.le]
  rw [div_eq_mul_inv, ← inv_pow, pow_succ]
  calc
    _ = d⁻¹^n * (‖p t‖ / d) := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr h₁.le) ((inv_le_inv₀ h₁ hl).mpr h₀) _)
      (div_le_div_of_nonneg_left (norm_nonneg _) h₂ h₃) (by positivity) (by positivity)

private theorem integrable_chargeResolventMoment (p : ℝ → ℝ) (hp : Measurable p) (n : ℕ)
    {z : ℝ} (hz : 0 < z) (h : IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0)) :
    IntegrableOn (fun t => p t / (t+z/hStar)^(n+1)) (Ioi 0) :=
  ((h.norm).const_mul ((z/hStar)⁻¹^n)).mono'
    (hp.div (by fun_prop)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      resolventMoment_integrand_bound p n hz le_rfl ht)

private theorem hasDerivAt_resolventMoment_integrand (p : ℝ → ℝ) (n : ℕ) {z t : ℝ}
    (hz : 0 < z) (ht : 0 < t) :
    HasDerivAt (fun z => p t / (t+z/hStar)^(n+1))
      (-(n+1 : ℝ)/hStar * (p t / (t+z/hStar)^(n+2))) z := by
  have hd : 0 < t+z/hStar := add_pos ht (div_pos hz charge_hStar_pos)
  have hlin : HasDerivAt (fun z => t+z/hStar) hStar⁻¹ z := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id z).mul_const hStar⁻¹).const_add t)
  have h := (((hlin.inv hd.ne').pow (n+1)).const_mul (p t))
  convert h using 1
  · funext x
    simp only [div_eq_mul_inv, inv_pow]
    rfl
  · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow]
    change -(↑n + 1) * hStar⁻¹ * (p t * (t + z * hStar⁻¹)⁻¹ ^ (n+2)) =
      p t * ((↑n + 1) * (t + z * hStar⁻¹)⁻¹ ^ n * (-hStar⁻¹ * (t + z * hStar⁻¹)⁻¹ ^ 2))
    rw [pow_succ (t+z*hStar⁻¹)⁻¹ (n+1), pow_succ (t+z*hStar⁻¹)⁻¹ n]
    ring

private theorem hasDerivAt_chargeResolventMoment (p : ℝ → ℝ) (hp : Measurable p)
    (hInt : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0))
    (n : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (chargeResolventMoment p n)
      (-(n+1 : ℝ)/hStar * chargeResolventMoment p (n+1) z) z := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (z t : ℝ) := p t / (t+z/hStar)^(n+1)
  let D : ℝ := -(n+1 : ℝ)/hStar
  let F' (z t : ℝ) := D * (p t / (t+z/hStar)^(n+2))
  have hmeas (z : ℝ) : StronglyMeasurable (F z) := (hp.div (by fun_prop)).stronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' z) μ :=
    (measurable_const.mul (hp.div (by fun_prop))).aestronglyMeasurable
  have hε : z/2 < z := half_lt_self hz
  have hε₀ : 0 < z/2 := half_pos hz
  let B (t : ℝ) := (‖D‖ * (z/2/hStar)⁻¹^(n+1)) * ‖p t / (t+z/2/hStar)‖
  have hB : Integrable B μ := ((hInt (z/2) hε₀).norm).const_mul _
  have hbound : ∀ᵐ t ∂μ, ∀ z' ∈ Ioi (z/2), ‖F' z' t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z' hz'
    change ‖D * (p t / (t+z'/hStar)^(n+2))‖ ≤ _
    rw [norm_mul]
    dsimp only [B]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (resolventMoment_integrand_bound p (n+1) hε₀ hz'.le ht)
      (norm_nonneg _)
  have hdiff : ∀ᵐ t ∂μ, ∀ z' ∈ Ioi (z/2), HasDerivAt (F · t) (F' z' t) z' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z' hz'
    exact hasDerivAt_resolventMoment_integrand p n (hε₀.trans hz') ht
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hε)
    (Eventually.of_forall fun x => (hmeas x).aestronglyMeasurable)
    (integrable_chargeResolventMoment p hp n hz (hInt z hz)) hmeas' hbound hB hdiff).2
  change HasDerivAt (chargeResolventMoment p n) (∫ t, F' z t ∂μ) z at h
  have he : (∫ t, F' z t ∂μ) = D * chargeResolventMoment p (n+1) z := by
    unfold F' chargeResolventMoment
    exact integral_const_mul D _
  rwa [he] at h

private theorem contDiffOn_chargeResolventMoment (p : ℝ → ℝ) (hp : Measurable p)
    (hInt : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0))
    (k n : ℕ) : ContDiffOn ℝ k (chargeResolventMoment p n) (Ioi 0) := by
  induction k generalizing n with
  | zero =>
    apply contDiffOn_zero.mpr
    exact fun z hz => (hasDerivAt_chargeResolventMoment p hp hInt n hz).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun z hz => (hasDerivAt_chargeResolventMoment p hp hInt n hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (contDiffOn_const.mul (ih (n+1))).congr fun z hz =>
      (hasDerivAt_chargeResolventMoment p hp hInt n hz).deriv

/-- The charge and its divided form are smooth at every positive mass
for the solved ordered charge equation. No differentiability of the
deflection spectrum in its integration variable is required. -/
theorem contDiffOn_solvedOrderedCharge (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ContDiffOn ℝ k A.u (Ioi 0) ∧ ContDiffOn ℝ k (fun z => A.u z/z) (Ioi 0) := by
  let p (t : ℝ) := deflection (orderedExponential c A t) t
  have hp : Measurable p := measurable_ordered_deflection c A
  have hi : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0) :=
    fun z hz => (hCharge z hz).1
  have hM : ContDiffOn ℝ k (chargeResolventMoment p 0) (Ioi 0) :=
    contDiffOn_chargeResolventMoment p hp hi k 0
  let D (z : ℝ) := z⁻¹ + A.fixedPoint⁻¹ + A.strength * chargeResolventMoment p 0 z
  have hD (z : ℝ) (hz : z ∈ Ioi 0) : A.u z = (D z)⁻¹ := by
    have he : (A.u z)⁻¹ = D z := by simpa [D, chargeResolventMoment] using (hCharge z hz).2
    rw [← he, inv_inv]
  have hInv : ContDiffOn ℝ k (fun z : ℝ => z⁻¹) (Ioi 0) :=
    contDiffOn_id.inv fun _ hz => (show (0 : ℝ) < _ from hz).ne'
  have hDcts : ContDiffOn ℝ k D (Ioi 0) :=
    (hInv.add contDiffOn_const).add (contDiffOn_const.mul hM)
  have hu : ContDiffOn ℝ k A.u (Ioi 0) := by
    apply (hDcts.inv ?_).congr hD
    intro z hz
    have hp := A.positive.2.2.1 z hz
    have he := hD z hz
    exact fun h => hp.ne' (by simpa [h] using he)
  have hId : ContDiffOn ℝ k (fun z : ℝ => z) (Ioi 0) := contDiffOn_id
  exact ⟨hu, hu.div hId fun z hz => (show 0 < z from hz).ne'⟩

end QG.Scalar.Scattering
