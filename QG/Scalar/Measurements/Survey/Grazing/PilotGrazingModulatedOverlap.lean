import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate

/-! Rapid decay of the overlap of two apertures with the same grazing carrier. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff InnerProductSpace SchwartzMap

open private fourierFactor fourierFactor_ne from QG.Boson.Labels.Fourier
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

set_option autoImplicit false

private abbrev Envelope := 𝓢(Space3, ℂ)

private def envelopeProduct (f g : Envelope) : Envelope :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g

private theorem envelopeProduct_apply (f g : Envelope) (x : Space3) :
    envelopeProduct f g x = f x * g x :=
  SchwartzMap.pairing_apply_apply _ f g x

private theorem envelopeProduct_seminorms {U : Set Envelope} (hU : IsCompact U) :
    ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧
      ∀ f ∈ U, ∀ g ∈ U, ∀ q,
        schwartzSeminormFamily ℝ Space3 ℂ q (envelopeProduct f g) ≤ S q := by
  have hBounds (q : ℕ × ℕ) : ∃ B ≥ (0 : ℝ),
      ∀ f ∈ U, schwartzSeminormFamily ℝ Space3 ℂ q f ≤ B := by
    have hContinuous := (schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm q
    obtain ⟨B, hB⟩ := hU.bddAbove_image hContinuous.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun f hf => (hB ⟨f, hf, rfl⟩).trans (le_max_right _ _)⟩
  choose B hBnonneg hB using hBounds
  let S (q : ℕ × ℕ) : ℝ :=
    ∑ i ∈ Finset.range (q.2 + 1), (q.2.choose i : ℝ) * B (q.1, i) * B (0, q.2 - i)
  have hS (q : ℕ × ℕ) : 0 ≤ S q := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBnonneg _)) (hBnonneg _)
  refine ⟨S, hS, ?_⟩
  rintro f hf g hg ⟨k, n⟩
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (hS (k, n))
  intro x
  have hFun : (envelopeProduct f g : Space3 → ℂ) = fun x => f x * g x :=
    funext (envelopeProduct_apply f g)
  rw [hFun]
  calc
    _ ≤ ‖x‖^k * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑f) x‖ *
          ‖iteratedFDeriv ℝ (n - i) (⇑g) x‖ :=
      mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_mul_le (f.smooth ⊤) (g.smooth ⊤) x (by simp)) (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (‖x‖^k * ‖iteratedFDeriv ℝ i (⇑f) x‖) *
          ‖iteratedFDeriv ℝ (n - i) (⇑g) x‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ S (k, n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left ((SchwartzMap.le_seminorm ℝ k i f x).trans (hB (k, i) f hf))
          (Nat.cast_nonneg _))
        ((SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g (n - i) x).trans (hB (0, n - i) g hg))
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hBnonneg _))

private theorem overlap_fourier (l : ℝ) (hl : 0 ≤ l) (y p : Space3) (f g : Envelope) :
    (fourierFactor : ℂ) *
      (∫ x, pilotGrazingModulate l y p f x * pilotGrazingModulate l y p g x) =
      (l⁻¹)^3 • QG.Scalar.Laboratory.faceFlatComplexFourier (envelopeProduct f g) (-((2*l) • p)) := by
  let F (X : Space3) := grazingCarrierPhase ((2*l) • p) X * envelopeProduct f g X
  have hScale (x : Space3) :
      pilotGrazingModulate l y p f x * pilotGrazingModulate l y p g x = F (l • (x-y)) := by
    simp only [pilotGrazingModulate, F, envelopeProduct_apply]
    rw [mul_mul_mul_comm, grazingCarrierPhase, ← Complex.exp_add, grazingCarrierPhase,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
    congr 2
    push_cast
    ring
  have hFourier : QG.Scalar.Laboratory.faceFlatComplexFourier (envelopeProduct f g) (-((2*l) • p)) =
      (fourierFactor : ℂ) * ∫ X, F X := by
    rw [faceFlatComplexFourier_apply]
    congr 1
    apply integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [F, grazingCarrierPhase, inner_neg_left, Complex.ofReal_neg]
    ring_nf
  simp_rw [hScale]
  rw [integral_sub_right_eq_self (fun x => F (l • x)) y,
    Measure.integral_comp_smul_of_nonneg volume F l (hR := hl),
    finrank_euclideanSpace_fin, hFourier, inv_pow, Complex.real_smul, Complex.real_smul]
  ring

/-- The overlap of two equally modulated apertures decays uniformly to every order
when the carrier momentum stays away from zero. -/
theorem pilotGrazingModulatedOverlap {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (r : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ l : ℝ, 1 ≤ l → ∀ y p : Space3, 1/2 ≤ ‖p‖ →
      ∀ f ∈ U, ∀ g ∈ U,
        ‖∫ x, pilotGrazingModulate l y p f x * pilotGrazingModulate l y p g x‖ ≤ C*(l⁻¹)^r := by
  obtain ⟨S, hS, hProduct⟩ := envelopeProduct_seminorms hU
  obtain ⟨A, _, hDecay⟩ := grazingEnvelope_fourier_decay S hS r
  let C := max 1 (A / ‖fourierFactor‖)
  refine ⟨C, le_max_left _ _, fun l hl y p hp f hf g hg => ?_⟩
  have hlpos : 0 < l := zero_lt_one.trans_le hl
  let k := -((2*l) • p)
  have hk : l ≤ 1 + ‖k‖ := by
    dsimp only [k]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*l by positivity)]
  have hFourier : ‖QG.Scalar.Laboratory.faceFlatComplexFourier (envelopeProduct f g) k‖ ≤ A * (l⁻¹)^r := by
    have hWeighted := hDecay (d := 1) zero_lt_one (envelopeProduct f g)
      (fun q => by simpa only [div_one] using hProduct f hf g hg q) k
    rw [inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hlpos r)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlpos.le hk r) (norm_nonneg _)).trans
      (by simpa only [div_one] using hWeighted)
  have hJac : (l⁻¹)^3 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hlpos.le) (inv_le_one_of_one_le₀ hl)
  have hNorm := congrArg norm (overlap_fourier l hlpos.le y p f g)
  rw [norm_mul, Complex.norm_real, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hlpos.le) 3)] at hNorm
  have hFactor : 0 < ‖fourierFactor‖ := norm_pos_iff.mpr fourierFactor_ne
  apply le_of_mul_le_mul_left _ hFactor
  rw [hNorm]
  calc
    _ ≤ ‖QG.Scalar.Laboratory.faceFlatComplexFourier (envelopeProduct f g) k‖ :=
      (mul_le_mul_of_nonneg_right hJac (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ A * (l⁻¹)^r := hFourier
    _ = ‖fourierFactor‖ * ((A / ‖fourierFactor‖) * (l⁻¹)^r) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hFactor.ne']
    _ ≤ ‖fourierFactor‖ * (C*(l⁻¹)^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        hFactor.le

end QG.Scalar.Measurements.Stations
