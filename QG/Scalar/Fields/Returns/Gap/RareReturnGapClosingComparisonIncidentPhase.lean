import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonDriftBound
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

/-! The scalar remaining after both cubic kick phases cancel. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private flight_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private normAmp_configuration from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private freePrice_nat from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening

/-- The exact scalar of the freely transported word, before removing its
ordinary displacement and the scalar of the translated quadratic. -/
def rareReturn_closing_incident_phase {c : Constants} (A : Shear c) (t b : ℝ) (g : Amp) : ℂ :=
  let τ := -1 / c.hbar
  let P := A.form (shift ((b : ℂ) • g))
  let Q := A.form (shift (freeFlight t ((b : ℂ) • g)))
  let a := configuration (Q.drift (-τ))
  let d := freeFlight t (configuration (P.drift τ))
  wave τ P.r * wave (-τ) Q.r * ordinaryPhase a d *
    wave (-τ) (Q.quadraticPart.translated (shift (a+d))).r

/-- The explicit phase is the one in the centered free-word factorization. -/
theorem rareReturn_closing_incident_phase_free_word {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) (t b : ℝ) {g : Amp}
    (hg : Amplitude g) (v : H.E) :
    let τ := -1 / c.hbar
    let f := (b : ℂ) • g
    let q := freeFlight t f
    let P := A.form (shift f)
    let Q := A.form (shift q)
    let X := configuration (Q.drift (-τ)) + freeFlight t (configuration (P.drift τ))
    let R := Q.quadraticPart.translated (shift X)
    let φ := rareReturn_closing_incident_phase A t b g
    ‖φ‖ = 1 ∧
      A.W S B (-q) ((S.fock c.hbar).free t (A.W S B f v)) =
        φ • S.displacement X (R.withoutScalar.action S B (-τ)
          ((S.fock c.hbar).free t (P.quadraticPart.action S B τ v))) :=
  A.closing_free_wait_centered S B t (amplitude_smul (b : ℂ) hg) v

private theorem incident_phase_remainder_bound {a d : Amp}
    (ha : Amplitude a) (hd : Amplitude d) (τ h : ℝ) :
    let u := ordinaryPhase a d * wave (-τ) h
    ‖u‖ = 1 ∧ ‖u⁻¹ - 1‖ ≤ normAmp a * normAmp d + |τ| * |h| := by
  intro u
  have he : u = wave 1 (-(pairAmp a d).im + (-τ)*h) := by
    simp only [u, ordinaryPhase, wave, ← Complex.exp_add, one_mul, Complex.ofReal_add,
      Complex.ofReal_neg]
    congr 1
    ring
  have hU : ‖u‖ = 1 := he ▸ waveNorm _ _
  have hU₀ : u ≠ 0 := by intro hu; simp [hu] at hU
  have hInv : ‖u⁻¹-1‖ = ‖u-1‖ := by
    rw [show u⁻¹-1 = u⁻¹*(1-u) by field_simp [hU₀], norm_mul, norm_inv, hU, inv_one,
      one_mul, norm_sub_rev]
  have hBound : ‖u-1‖ ≤ |-(pairAmp a d).im + (-τ)*h| := by
    rw [he]
    simpa only [abs_one, sub_zero, one_mul, wave, mul_zero, Complex.ofReal_zero, Complex.exp_zero]
      using wave_sub_bound 1 (-(pairAmp a d).im + (-τ)*h) 0
  refine ⟨hU, ?_⟩
  rw [hInv]
  exact hBound.trans ((abs_add_le _ _).trans
    (add_le_add ((abs_neg _).le.trans ((Complex.abs_im_le_norm _).trans (pair_bound ha hd)))
      (by rw [abs_mul, abs_neg])))

set_option maxHeartbeats 1000000 in
/-- On the unit count window the ratio of the product of the actual opening
and closing cubic scalars to the exact free word's phase differs from
one by a uniform constant times `(L*b²)^2`. The two coherent labels in the
Weyl phase use the sharp two-annular-leg drift bound. -/
theorem rareReturn_closing_incident_phase_rate {c : Constants} (A : Shear c)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ K > (0 : ℝ), ∀ᶠ L in atTop,
      ∀ (_B : WhiteBasis) (t : ℝ) {g : Amp}, Amplitude g →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift g) k = 0) →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift (freeFlight t g)) k = 0) →
        ‖shift g‖ ≤ L*N → ‖shift (freeFlight t g)‖ ≤ L*N →
        ∀ (b : ℝ), L*b^2 ≤ 1 →
          let q := freeFlight t g
          let τ := -1 / c.hbar
          let a := wave τ (b^3 * (A.form (shift g)).r)
          let a' := wave (-τ) (b^3 * (A.form (shift q)).r)
          let φ := rareReturn_closing_incident_phase A t b g
          let θ := φ⁻¹ * a' * a
          ‖φ‖ = 1 ∧ ‖θ-1‖ ≤ K * (L*b^2)^2 := by
  obtain ⟨D, hD, hDrift⟩ := rareReturn_closing_two_annular_drift_bound A hδ hM
  obtain ⟨F, hF, hContract⟩ := rareReturn_annular_linear_contraction A hδ hM
  let τ := -1 / c.hbar
  let Hlog (L : ℝ) := rareReturn_annularLog δ L
  let Kd := D * |τ| * N^2
  let Kq := 3*F*N*(4*Kd)^2
  have hKd : 0 ≤ Kd := by dsimp [Kd]; positivity
  have hKq : 0 ≤ Kq := by dsimp [Kq]; positivity
  refine ⟨1+Kd^2+|τ| * Kq, by positivity, ?_⟩
  have hLog₁ (L : ℝ) : 1 ≤ Hlog L := le_max_left _ _
  have hLog₀ (L : ℝ) : 0 ≤ Hlog L := zero_le_one.trans (hLog₁ L)
  have hH : subpower atTop id Hlog 0 := by
    have h := radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ
    change subpower atTop id (fun L => max 1 (1 * Hlog L)) 0 at h
    simpa only [one_mul, max_eq_right (hLog₁ _)] using h
  filter_upwards [(freePrice_nat hH hLog₀ 4) (1/2) (by norm_num), eventually_ge_atTop (1 : ℝ)]
    with L hHL hL₁
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  intro B t g hg hBandg hBandq hNormg hNormq b hb q aτ a a' φ θ
  let s := L*b^2
  let P := A.form (shift g)
  let Q := A.form (shift q)
  let Pb := A.form (shift ((b : ℂ) • g))
  let Qb := A.form (shift ((b : ℂ) • q))
  let u := configuration (Qb.drift (-τ))
  let v := freeFlight t (configuration (Pb.drift τ))
  let d := shift (u+v)
  let η := (Qb.quadraticPart.translated d).r
  let ψ := ordinaryPhase u v * wave (-τ) η
  have hq : Amplitude q := freeFlight_valid t hg
  have hu : Amplitude u := config_valid _
  have hv : Amplitude v := freeFlight_valid t (config_valid _)
  have hS : 0 ≤ s := mul_nonneg hL.le (sq_nonneg _)
  have hSmall : Real.sqrt L * |b| ≤ 1 := by
    have hSq : (Real.sqrt L * |b|)^2 = s := by rw [mul_pow, Real.sq_sqrt hL.le, sq_abs]
    nlinarith only [hSq, hb, mul_nonneg (Real.sqrt_nonneg L) (abs_nonneg b)]
  have hHL' : (Hlog L)^4 ≤ Real.sqrt L := by
    simpa only [id_eq, zero_add, abs_of_nonneg (pow_nonneg (hLog₀ L) 4), Real.sqrt_eq_rpow] using hHL
  have hSmall' : (Hlog L)^4 * |b| ≤ 1 :=
    (mul_le_mul_of_nonneg_right hHL' (abs_nonneg _)).trans hSmall
  have hDrift' (z : realFrameSpace) (hBand :
      ∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep z k = 0)
      (hNorm : ‖z‖ ≤ L*N) (σ : ℝ) (hσ : |σ| = |τ|) :
      b^2 * ‖(A.form z).drift σ‖ ≤ Kd * s := by
    have h := (hDrift hL z σ hBand).1
    rw [hσ] at h
    calc
      _ ≤ b^2 * ((D/L) * |τ| * ‖z‖^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ b^2 * ((D/L) * |τ| * (L*N)^2) := by gcongr
      _ = _ := by dsimp only [Kd, s]; field_simp [hL.ne']
  have hU : normAmp u ≤ Kd * s := by
    rw [normAmp_configuration, show Qb.drift (-τ) = b^2 • Q.drift (-τ) from A.wick_drift_smul hq b (-τ),
      norm_smul, Real.norm_of_nonneg (sq_nonneg b)]
    exact hDrift' _ hBandq hNormq (-τ) (abs_neg _)
  have hV : normAmp v ≤ Kd * s := by
    dsimp only [v]
    rw [normAmp_flight, normAmp_configuration, show Pb.drift τ = b^2 • P.drift τ from A.wick_drift_smul hg b τ,
      norm_smul, Real.norm_of_nonneg (sq_nonneg b)]
    exact hDrift' _ hBandg hNormg τ rfl
  have hSum : normAmp (u+v) ≤ normAmp u + normAmp v := by
    rw [← ampLp_norm (amplitude_add hu hv), ampLp_add hu hv, ← ampLp_norm hu, ← ampLp_norm hv]
    exact norm_add_le _ _
  have hD' : ‖d‖ ≤ 4*Kd*s :=
    (shift_bound (amplitude_add hu hv)).trans ((mul_le_mul_of_nonneg_left
      (hSum.trans (add_le_add hU hV)) (by norm_num)).trans_eq (by ring))
  have hCoeff : |Q.B d d| ≤ 3*F*(Hlog L)^4*N*‖d‖^2 := by
    have h := (hContract hL (shift q) B hBandq).1 d d
    rw [show Q.B d d = 3*A.A (shift q) d d from A.form_B _ _ _, abs_mul, abs_of_nonneg (by norm_num)]
    calc
      _ ≤ 3 * (F * (Hlog L)^4 / L * ‖shift q‖ * ‖d‖ * ‖d‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs, Hlog] using h) (by norm_num)
      _ ≤ 3 * (F * (Hlog L)^4 / L * (L*N) * ‖d‖ * ‖d‖) := by gcongr
      _ = _ := by field_simp [hL.ne']
  have hEta : η = b * Q.B d d := by
    simp only [η, WickForm.translated, WickForm.quadraticPart, zero_apply, add_zero, zero_add]
    dsimp only [Qb, Q]
    rw [shift_smul b hq]
    exact (A.moment_coeff b (shift q) d d).1
  have hη : |η| ≤ Kq * s^2 := by
    rw [hEta, abs_mul]
    calc
      _ ≤ |b| * (3*F*(Hlog L)^4*N*‖d‖^2) := mul_le_mul_of_nonneg_left hCoeff (abs_nonneg _)
      _ ≤ |b| * (3*F*(Hlog L)^4*N*(4*Kd*s)^2) := by gcongr
      _ = ((Hlog L)^4 * |b|) * (Kq*s^2) := by dsimp only [Kq]; ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmall' (by positivity)
  have hScalarg : Pb.r = b^3 * P.r := by
    dsimp only [Pb, P]
    rw [shift_smul b hg]
    exact (A.moment_coeff b (shift g) 0 0).2.2
  have hScalarq : Qb.r = b^3 * Q.r := by
    dsimp only [Qb, Q]
    rw [shift_smul b hq]
    exact (A.moment_coeff b (shift q) 0 0).2.2
  have hφ : φ = a * a' * ψ := by
    dsimp only [φ, rareReturn_closing_incident_phase]
    rw [flight_smul]
    change wave τ Pb.r * wave (-τ) Qb.r * ordinaryPhase u v * wave (-τ) η = _
    rw [hScalarg, hScalarq]
    dsimp only [a, a', aτ, P, Q, τ, ψ]
    ring
  obtain ⟨hψ, hPrice⟩ := incident_phase_remainder_bound hu hv τ η
  have hψ₀ : ψ ≠ 0 := by intro hz; simp [ψ, hz] at hψ
  have ha₀ : a ≠ 0 := Complex.exp_ne_zero _
  have ha₀' : a' ≠ 0 := Complex.exp_ne_zero _
  have hθ : θ = ψ⁻¹ := by
    dsimp only [θ]
    rw [hφ]
    field_simp [ha₀, ha₀', hψ₀]
  have hPhase : ‖φ‖ = 1 := by
    rw [hφ, norm_mul, norm_mul, show ‖a‖ = 1 from waveNorm _ _, show ‖a'‖ = 1 from waveNorm _ _]
    simpa only [one_mul] using hψ
  refine ⟨hPhase, ?_⟩
  rw [hθ]
  refine hPrice.trans ?_
  calc
    _ ≤ (Kd*s)*(Kd*s) + |τ| * (Kq*s^2) :=
      add_le_add (mul_le_mul hU hV (by dsimp [normAmp]; positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hη (abs_nonneg _))
    _ = (Kd^2 + |τ| * Kq)*s^2 := by ring
    _ ≤ _ := by gcongr; linarith

end QG.Scalar.Fields
