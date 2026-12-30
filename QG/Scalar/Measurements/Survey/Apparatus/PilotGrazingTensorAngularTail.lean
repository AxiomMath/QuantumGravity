import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularTail

/-! The exterior spectral gap pays the full tensor degree multiplier.
The remaining angular energy is the scalar Fourier residual on the same sphere. -/

noncomputable section

open MeasureTheory
open scoped Classical ContDiff SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null
open QG.Scalar.Barriers (modes)
open private complexify from QG.Boson.Labels.Fourier
open private angular_coefficient_bessel from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularTail

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem tensorAngularGain_le (j : ModeIndex) (hj : j.type = .odd) :
    ‖(grazingTensorAngularGain j : ℂ)‖ ≤ 3 * (j.degree : ℝ)^2 := by
  let l : ℝ := j.degree
  let eigen : ℝ := l * (l + 1)
  have hl : 2 ≤ l := by
    dsimp only [l]
    exact_mod_cast j.high (show j.type ≠ .scalar by simp [hj])
  have heigen : 0 < eigen := by dsimp [eigen]; positivity
  have heigen' : 0 < eigen - 2 := by dsimp [eigen]; nlinarith
  have hs : 0 < 2 / (eigen * (eigen - 2)) := by positivity
  have h₁ : eigen ≤ 3/2 * l^2 := by dsimp [eigen]; nlinarith
  have h₂ : eigen - 2 ≤ 3/2 * l^2 := by linarith
  rw [Complex.norm_real, Real.norm_eq_abs]
  simp only [grazingTensorAngularGain, hj, ite_true]
  change |(Real.sqrt (2 / (eigen * (eigen - 2))) / 2)⁻¹| ≤ _
  rw [abs_of_nonneg (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [inv_pow, div_pow, Real.sq_sqrt hs.le]
  have he : (2 / (eigen * (eigen - 2)) / 2^2)⁻¹ = 2 * eigen * (eigen - 2) := by
    field_simp
  rw [he]
  calc
    _ ≤ 2 * (3/2 * l^2) * (3/2 * l^2) := by gcongr
    _ ≤ (3 * (j.degree : ℝ)^2)^2 := by change _ ≤ (3*l^2)^2; nlinarith [sq_nonneg (l^2)]

private theorem angularGap_pay_multiplier {g η Q l A C T : ℝ} (m : ℕ)
    (hη : 0 < η) (hQ : 0 < Q) (hA : 0 ≤ A) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hGap : η * (Q^2 + l^2) ≤ |g|)
    (hExact : |g|^(m+1) * T ≤ A * (3*l^2) * C) :
    (η * Q^2)^m * T ≤ (A * (3/η)) * C := by
  have hG : 0 < |g| := (show 0 < η * (Q^2 + l^2) by positivity).trans_le hGap
  have hQG : η * Q^2 ≤ |g| := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg l)) hη.le).trans hGap
  have hlG : 3*l^2 ≤ (3/η) * |g| := by
    have h := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg Q)) hη.le).trans hGap
    calc
      _ = (3/η) * (η * l^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  apply (mul_le_mul_iff_right₀ hG).mp
  calc
    _ = ((η * Q^2)^m * |g|) * T := by ring
    _ ≤ |g|^(m+1) * T := by
      rw [pow_succ |g| m]
      gcongr
    _ ≤ _ := hExact
    _ ≤ (A * ((3/η) * |g|)) * C := by gcongr
    _ = _ := by ring

abbrev GrazingOddIndex := {i : SolidHarmonicIndex // 2 ≤ i.1}

private def grazingOddIndexMode (i : GrazingOddIndex) : ModeIndex :=
  ⟨.odd, i.val.1, i.val.2, fun _ => i.property⟩

theorem grazingLiteralTT_oddTail_sphere_of_gap
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖)
    {r η Q : ℝ} (hr : 0 < r) (hη : 0 < η) (hQ : 0 < Q) (center : ℝ) (m : ℕ)
    (s : Finset GrazingOddIndex)
    (hgap : ∀ j ∈ s, η * (Q^2 + (j.val.1 : ℝ)^2) ≤
      |(j.val.1 : ℝ) * (j.val.1 + 1) - center|) :
    let f := complexify (grazingLiteralScalarTest b hH hb z ξ hd sine)
    let F := grazingComplexFourier ((grazingSchwartzCentered center)^[m+1] f)
    let A := |(d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹| * r * (3/η)
    let T := fun n i j =>
      fourierSlice ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0) : Slice)
        (r • n.val) (tt i j)
    (η * Q^2)^(2*m) * (∑ j ∈ s, ‖grazingTensorAngularCoefficient (grazingOddIndexMode j) T‖^2) ≤
      A^2 * ∫ n : Angle, ‖F (r • n.val)‖^2 ∂solid := by
  intro f F A T
  have hF : Continuous (fun x => F (r • x)) := F.continuous.comp (continuous_id.const_smul r)
  let emb : GrazingOddIndex ↪ SolidHarmonicIndex := ⟨Subtype.val, Subtype.val_injective⟩
  have hB := angular_coefficient_bessel modes (s.map emb) hF
  rw [Finset.sum_map] at hB
  have hPoint (p : GrazingOddIndex) (hp : p ∈ s) :
      (η * Q^2)^m * ‖grazingTensorAngularCoefficient (grazingOddIndexMode p) T‖ ≤
        A * ‖grazingScalarAngularCoefficient modes p.val.1 p.val.2 (fun x => F (r • x))‖ := by
    let j := grazingOddIndexMode p
    have hj : j.type ≠ .scalar := by simp [j, grazingOddIndexMode]
    have he := congrArg norm
      (grazingLiteralTT_fourierSphere_coefficient_centered χ b hH hb z ξ hd K w sine hann j hj hr center (m+1))
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos hr] at he
    have he' : |Null.angular j - center|^(m+1) * ‖grazingTensorAngularCoefficient j T‖ =
      |(d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹| * r *
        ‖(grazingTensorAngularGain j : ℂ)‖ *
        ‖grazingScalarAngularCoefficient modes p.val.1 p.val.2 (fun x => F (r • x))‖ := by
      simpa only [abs_mul, Complex.norm_real, Real.norm_eq_abs, j, T, F, f, grazingOddIndexMode] using he
    refine angularGap_pay_multiplier (g := Null.angular j - center) (l := j.degree)
      m hη hQ (by positivity) (norm_nonneg _) (norm_nonneg _) (hgap p hp) ?_
    rw [he']
    gcongr
    exact tensorAngularGain_le j rfl
  calc
    _ ≤ A^2 * ∑ j ∈ s, ‖grazingScalarAngularCoefficient modes j.val.1 j.val.2 (fun x => F (r • x))‖^2 := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have h := pow_le_pow_left₀ (by positivity : 0 ≤
        (η * Q^2)^m * ‖grazingTensorAngularCoefficient (grazingOddIndexMode p) T‖) (hPoint p hp) 2
      rwa [mul_pow ((η * Q^2)^m), mul_pow A, ← pow_mul, mul_comm m 2] at h
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (sq_nonneg _)

/-- Complete squared exterior odd coefficient bound at every nonzero
momentum radius, after paying the degree multiplier by one power of the gap. -/
theorem grazingLiteralTT_oddTail_sphere_outsideDegreeBand
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖)
    {r Q μ M u : ℝ} (hr : 0 < r) (hQ : 0 < Q) (hμ : 0 < μ) (hMin : μ ≤ u) (hMax : u ≤ M)
    (m : ℕ) :
    let η := min (μ^2) 1 / 4
    let center := Q^2 * u^2
    let f := complexify (grazingLiteralScalarTest b hH hb z ξ hd sine)
    let F := grazingComplexFourier ((grazingSchwartzCentered center)^[m+1] f)
    let A := |(d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹| * r * (3/η)
    let T := fun n i j =>
      fourierSlice ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0) : Slice)
        (r • n.val) (tt i j)
    let tail := fun j : GrazingOddIndex =>
      if (j.val.1 : ℝ) + 1 ≤ Q * μ / 2 ∨ 2 * Q * M ≤ j.val.1 then
        ‖grazingTensorAngularCoefficient (grazingOddIndexMode j) T‖^2
      else 0
    Summable tail ∧
      (∑' j, tail j) ≤ (A / (η * Q^2)^m)^2 * ∫ n : Angle, ‖F (r • n.val)‖^2 ∂solid := by
  intro η center f F A T tail
  let outside (j : GrazingOddIndex) : Prop :=
    (j.val.1 : ℝ) + 1 ≤ Q * μ / 2 ∨ 2 * Q * M ≤ j.val.1
  have hη : 0 < η := div_pos (lt_min (by positivity) zero_lt_one) (by norm_num)
  have hP : 0 < (η * Q^2)^(2*m) := by positivity
  have htail (s : Finset GrazingOddIndex) :
      (∑ j ∈ s, tail j) ≤ (A / (η * Q^2)^m)^2 * ∫ n : Angle, ‖F (r • n.val)‖^2 ∂solid := by
    have hg (j : GrazingOddIndex) (hj : j ∈ s.filter outside) :
        η * (Q^2 + (j.val.1 : ℝ)^2) ≤ |(j.val.1 : ℝ) * (j.val.1 + 1) - center| :=
      grazingAngularGap_outsideDegreeBand hμ hQ.le hMin hMax (Finset.mem_filter.mp hj).2
    have h := grazingLiteralTT_oddTail_sphere_of_gap χ b hH hb z ξ hd K w sine hann
      hr hη hQ center m (s.filter outside) hg
    change (η * Q^2)^(2*m) * (∑ j ∈ s.filter outside,
      ‖grazingTensorAngularCoefficient (grazingOddIndexMode j) T‖^2) ≤
        A^2 * ∫ n : Angle, ‖F (r • n.val)‖^2 ∂solid at h
    rw [Finset.sum_filter] at h
    change (η * Q^2)^(2*m) * (∑ j ∈ s, tail j) ≤ _ at h
    calc
      _ ≤ (A^2 * ∫ n : Angle, ‖F (r • n.val)‖^2 ∂solid) / (η * Q^2)^(2*m) :=
        (le_div_iff₀ hP).2 ((mul_comm _ _).le.trans h)
      _ = _ := by rw [div_pow, ← pow_mul, mul_comm m 2]; ring
  have h0 : ∀ j, 0 ≤ tail j := by intro j; dsimp only [tail]; split <;> positivity
  exact ⟨summable_of_sum_le h0 htail, Real.tsum_le_of_sum_le h0 htail⟩

end QG.Scalar.Laboratory.NativePilotAdmission
