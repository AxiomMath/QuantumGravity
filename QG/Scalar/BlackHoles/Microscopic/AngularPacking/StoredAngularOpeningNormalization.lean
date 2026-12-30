import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularNormalization

/-! Specialize the literal normalization bound to the original opening. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Binding
open QG.ScalarModel.BH hiding count
open scoped Classical

namespace QG.Scalar.Microscopic.StoredAngularOpeningNormalization

open StoredPartnerColumns (count)
open StoredAngularUniformOpening (width width_and_degree_rate)
open StoredAngularUniformCut (makeEnvelope UniformEnvelope)
open StoredAngularScaledBands (collar)
open StoredPolygonCoordinates (length_pos)
open private width_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformOpening
open private cutData cutCoefficient from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformCut
open private mass mass_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerHalfDensity

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {m τ C : ℝ}

private theorem opening_price_pos (P : QG.Canonical.BH.IdleLaw.Opening B s) :
    0 < P.d.partner := P.d.allowed.2.2.2.2.2.2.2.2.1

private theorem opening_constant_pos (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) : 0 < C :=
  (mul_pos (by norm_num) (zero_lt_one.trans P.ports.large)).trans hports

private theorem opening_width_budget (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) (hm : 0 < m) (odd : Bool) :
    2*width odd P.d.partner m τ C ≤ C*m^(-1+τ) := by
  have h := min_le_right (P.d.partner/(64*count odd)) (C*m^(-1+τ)/4)
  have hb := mul_nonneg (opening_constant_pos P hports).le (Real.rpow_nonneg hm.le (-1+τ))
  unfold width
  linarith

private def openingCutData (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) (hdesign : P.d.C < C) (hm : 0 < m) (odd : Bool) :
    StoredPartnerHalfDensity.Data c s P.d.partner m τ C odd :=
  cutData (opening_price_pos P) (width_pos (opening_price_pos P) hm (opening_constant_pos P hports) odd)
    (min_le_left _ _) (collar P hports hdesign odd) (opening_width_budget (τ := τ) P hports hm odd)

/-- The squared Cartesian norm of the literal unnormalized profile in
the opening used by the stored representation. -/
def openingMass (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) (hdesign : P.d.C < C) (hm : 0 < m) (odd : Bool) : ℝ :=
  mass (openingCutData (τ := τ) P hports hdesign hm odd)

theorem openingMass_eq_integral (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) (hdesign : P.d.C < C) (hm : 0 < m) (odd : Bool) :
    openingMass (τ := τ) P hports hdesign hm odd =
      ∫ k : Shell (count odd), ‖StoredPolygonCoordinates.pull c
        (cutCoefficient P.d.partner odd
          (width_pos (τ := τ) (opening_price_pos P) hm (opening_constant_pos P hports) odd)) k‖^2 := rfl

/-- The envelope in the original opening theorem uses exactly this
Cartesian normalizing factor. -/
theorem original_envelope (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) (hdesign : P.d.C < C) (hm : 0 < m) (odd : Bool)
    (k : Shell (count odd)) :
    (makeEnvelope (c := c) (opening_price_pos P)
      (width_pos (τ := τ) (opening_price_pos P) hm (opening_constant_pos P hports) odd)
      (min_le_left _ _) (collar P hports hdesign odd)
      (opening_width_budget (τ := τ) P hports hm odd)).envelope.fn k =
      (↑((Real.sqrt (openingMass (τ := τ) P hports hdesign hm odd))⁻¹) : ℂ) *
        StoredPolygonCoordinates.pull c
          (cutCoefficient P.d.partner odd
            (width_pos (τ := τ) (opening_price_pos P) hm (opening_constant_pos P hports) odd)) k := rfl

/-- At the exact opening width the lower constant depends only on the
fixed physical constants and the scalar sector. -/
theorem opening_mass_lower (c : Constants) (odd : Bool) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m τ C : ℝ}
        (P : QG.Canonical.BH.IdleLaw.Opening B s)
        (hports : 7*P.ports.C < C) (hdesign : P.d.C < C) (hm : 0 < m),
        K * (width odd P.d.partner m τ C)^(3*count odd) /
          (P.d.partner/c.length)^(3*count odd-4) ≤
          openingMass (τ := τ) P hports hdesign hm odd := by
  obtain ⟨K, hK, hmass⟩ := StoredAngularNormalization.mass_lower c odd
  refine ⟨K, hK, fun P hports hdesign hm => ?_⟩
  exact hmass (opening_price_pos P)
    (width_pos (opening_price_pos P) hm (opening_constant_pos P hports) odd)
    (min_le_left _ _) (collar P hports hdesign odd) (opening_width_budget P hports hm odd)

/-- A fixed polynomial bound for the factor multiplying the original
unnormalized Cartesian wave. The exponent is 16 or 19 in the two sectors. -/
theorem opening_invSqrt_le (c : Constants) (odd : Bool) (C : ℝ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m τ : ℝ}
        (P : QG.Canonical.BH.IdleLaw.Opening B s)
        (hports : 7*P.ports.C < C) (hdesign : P.d.C < C)
        (hm : 0 < m), threshold s ≤ m → 0 ≤ τ → τ ≤ 7/36 →
        (Real.sqrt (openingMass (τ := τ) P hports hdesign hm odd))⁻¹ ≤
          K₀ * m^(3*count odd-2) := by
  obtain ⟨K, hK, hmass⟩ := opening_mass_lower c odd
  by_cases hC : 0 < C
  · let N := 3*count odd
    let A := 450*C+4/C
    let B₀ := C/c.length
    let T := (A^N * B₀^(N-4))/K
    have hA : 0 < A := by dsimp [A]; positivity
    have hB₀ : 0 < B₀ := div_pos hC (length_pos c)
    have hT : 0 < T := by dsimp [T]; positivity
    refine ⟨Real.sqrt T, Real.sqrt_pos.mpr hT, ?_⟩
    intro x w f J F B s m τ P hports hdesign hm hthreshold hτ₀ hτ
    let δ := width odd P.d.partner m τ C
    let a := P.d.partner/c.length
    let M := openingMass (τ := τ) P hports hdesign hm odd
    have he := opening_price_pos P
    have ha : 0 < a := div_pos he (length_pos c)
    have hδ : 0 < δ := width_pos he hm hC odd
    let R := r s.1
    have hR : 1 ≤ R := by unfold R r; exact one_le_pow₀ (by norm_num)
    have hRm : R^(9/10:ℝ) ≤ m := hthreshold
    have hm₁ : 1 ≤ m := (Real.one_le_rpow hR (by norm_num : (0:ℝ) ≤ 9/10)).trans hRm
    have hwnd : δ⁻¹ ≤ A*m := by
      have hdegree : 0 ≤ (Jp s : ℝ)/P.d.partner := div_nonneg (Nat.cast_nonneg _) he.le
      have hw := (le_add_of_nonneg_right hdegree).trans (width_and_degree_rate P hports hthreshold hτ odd)
      have hpow : m^(1-τ) ≤ m := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hm₁ (show 1-τ ≤ 1 by linarith))
      exact hw.trans (mul_le_mul_of_nonneg_left hpow hA.le)
    have hscale : a ≤ B₀*m := by
      have hprice : P.d.partner ≤ P.d.C * R^(2/5:ℝ) := P.d.allowed.2.2.2.2.2.2.2.2.2
      have hpow : R^(2/5:ℝ) ≤ m :=
        (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (2/5:ℝ) ≤ 9/10)).trans hRm
      have h := hprice.trans (mul_le_mul hdesign.le hpow (Real.rpow_nonneg (zero_le_one.trans hR) _) hC.le)
      exact (div_le_div_of_nonneg_right h (length_pos c).le).trans_eq (by dsimp [B₀]; ring)
    have hM : K*δ^N/a^(N-4) ≤ M := hmass P hports hdesign hm
    have hmpos : 0 < K*δ^N/a^(N-4) := div_pos (mul_pos hK (pow_pos hδ _)) (pow_pos ha _)
    have hM₀ := hmpos.trans_le hM
    have hMinv : M⁻¹ ≤ a^(N-4)*δ⁻¹^N/K := by
      calc
        _ ≤ (K*δ^N/a^(N-4))⁻¹ := inv_anti₀ hmpos hM
        _ = _ := by rw [inv_div, inv_pow]; field_simp [hK.ne', hδ.ne']
    have hN : 4 ≤ N := by cases odd <;> decide
    have hpow : N + (N-4) = 2*(N-2) := by omega
    have hproduct : M⁻¹ ≤ T * m^(2*(N-2)) := by
      calc
        _ ≤ ((B₀*m)^(N-4))*((A*m)^N)/K := hMinv.trans
          (div_le_div_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ ha.le hscale _) (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hwnd _)
              (pow_nonneg (inv_nonneg.mpr hδ.le) _) (pow_nonneg (mul_nonneg hB₀.le hm.le) _)) hK.le)
        _ = _ := by
          simp only [mul_pow, ← hpow, pow_add, T]
          ring
    have hsq : ((Real.sqrt M)⁻¹)^2 ≤ (Real.sqrt T * m^(N-2))^2 := by
      rw [inv_pow, Real.sq_sqrt hM₀.le, mul_pow, Real.sq_sqrt hT.le,
        ← pow_mul, mul_comm (N-2) 2]
      exact hproduct
    exact (sq_le_sq₀ (inv_nonneg.mpr (Real.sqrt_nonneg M))
      (mul_nonneg (Real.sqrt_nonneg T) (pow_nonneg hm.le _))).mp hsq
  · exact ⟨1, zero_lt_one, fun P hp => (hC (opening_constant_pos P hp)).elim⟩

/-- The corresponding polynomial lower bound for the Cartesian squared norm. -/
theorem opening_mass_poly_lower (c : Constants) (odd : Bool) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m τ : ℝ}
        (P : QG.Canonical.BH.IdleLaw.Opening B s)
        (hports : 7*P.ports.C < C) (hdesign : P.d.C < C)
        (hm : 0 < m), threshold s ≤ m → 0 ≤ τ → τ ≤ 7/36 →
        K / m^(2*(3*count odd-2)) ≤ openingMass (τ := τ) P hports hdesign hm odd := by
  obtain ⟨L, hL, hnorm⟩ := opening_invSqrt_le c odd C
  refine ⟨(L^2)⁻¹, inv_pos.mpr (sq_pos_of_pos hL), ?_⟩
  intro x w f J F B s m τ P hports hdesign hm hthreshold hτ₀ hτ
  let M := openingMass (τ := τ) P hports hdesign hm odd
  let d := 3*count odd-2
  have hM : 0 < M := mass_pos (openingCutData (τ := τ) P hports hdesign hm odd)
  have h := hnorm P hports hdesign hm hthreshold hτ₀ hτ
  have hs := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg M)) h 2
  rw [inv_pow, Real.sq_sqrt hM.le, mul_pow, ← pow_mul, mul_comm d 2] at hs
  change (L^2)⁻¹ / m^(2*d) ≤ M
  rw [← one_div, div_div]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hL) (pow_pos hm _))).mpr
  have hp := mul_le_mul_of_nonneg_right hs hM.le
  rw [inv_mul_cancel₀ hM.ne', mul_comm _ M] at hp
  exact hp

end QG.Scalar.Microscopic.StoredAngularOpeningNormalization
