import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

/-! Separation of the Wick quadratic, the coherent drift, and the scalar action. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Boson

open ScalarModel Recognition

def WickForm.quadraticPart (P : WickForm) : WickForm where
  B := P.B
  L := 0
  r := 0
  symm := P.symm
  hs := P.hs

private def affinePart (L : WhiteLinear) (r : ℝ) : WickForm where
  B := 0
  L := L
  r := r
  symm := by simp
  hs b := by simp

private theorem affine_poly (L : WhiteLinear) (r : ℝ) (B : WhiteBasis)
    (n : ℕ) (a : Fin n → ℝ) :
    (affinePart L r).poly B n a = L (assemble B a) + r := by
  simp [WickForm.poly_eq, affinePart]

private def riesz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm L

private theorem riesz_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] ℝ) (y : E) : ⟪riesz L, y⟫_ℝ = L y :=
  InnerProductSpace.toDual_symm_apply

private theorem riesz_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] ℝ) (r : ℝ) : riesz (r • L) = r • riesz L := by
  unfold riesz
  simpa only [starRingEnd_apply, star_trivial] using
    map_smulₛₗ (InnerProductSpace.toDual ℝ E).symm r L

/-- Real configuration label of the coherent drift in a Wick multiplier. -/
def WickForm.drift (P : WickForm) (t : ℝ) : realFrameSpace := (-t) • riesz P.L

private theorem affine_action {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    (L : WhiteLinear) (r t : ℝ) (v : H.E) :
    (affinePart L r).action S B t v =
      Recognition.wave t r • S.M ((-t) • riesz L) v := by
  let u := riesz L
  let d := (-t) • u
  have hL (y : realFrameSpace) : L y = ⟪u, y⟫_ℝ := (riesz_apply L y).symm
  have hLim := ((S.M_continuous v).tendsto d).comp (project_tendsto B d)
  refine tendsto_nhds_unique ((affinePart L r).tendsto S B t v) ((hLim.const_smul _).congr ?_)
  intro n
  have hEq : Recognition.wave t ∘ (affinePart L r).poly B n =
      Recognition.wave t r • gaussChar (readout B n d) := by
    funext a
    rw [Function.comp_apply, affine_poly, hL, real_inner_comm, assemble_inner]
    have hSum :
        (∑ i : Fin n, readout B n d i * a i) = -(t * ∑ i : Fin n, a i * readout B n u i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change readout B n ((-t) • u) i * a i = _
      rw [show readout B n ((-t) • u) i = (-t) * readout B n u i from
        real_inner_smul_right (B i.val) u (-t)]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, Recognition.wave, gaussChar, Complex.ofReal_add,
      mul_add, Complex.exp_add, hSum, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
    exact mul_comm _ _
  rw [WickForm.step, S.cylinder_apply, hEq, bounded_smul _ (gaussBB _), S.joint_M]
  rfl

/-- Each Wick kick is a scalar phase, an ordinary coherent drift and a
quadratic Wick multiplier. Its drift is the Riesz representative of the
linear Wick coefficient, with the displacement sign from `gaussChar`. -/
theorem WickForm.action_split {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    (P : WickForm) (t : ℝ) (v : H.E) :
    P.action S B t v = Recognition.wave t P.r •
      S.M (P.drift t) (P.quadraticPart.action S B t v) := by
  rw [WickForm.drift, ← affine_action S B P.L P.r]
  symm
  apply (affinePart P.L P.r).action_add S B _ P _ t v
  intro n a
  rw [affine_poly]
  simp only [WickForm.poly_eq, WickForm.quadraticPart, zero_apply, add_zero]
  ring

/-- Remove the scalar coefficient while preserving the quadratic and linear parts. -/
def WickForm.withoutScalar (P : WickForm) : WickForm := { P with r := 0 }

theorem WickForm.action_remove_scalar {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    (P : WickForm) (t : ℝ) (v : H.E) :
    P.action S B t v = Recognition.wave t P.r • P.withoutScalar.action S B t v := by
  have he : ∀ n a, P.poly B n a = (affinePart 0 P.r).poly B n a + P.withoutScalar.poly B n a := by
    intro n a
    rw [affine_poly]
    simp only [WickForm.poly_eq, WickForm.withoutScalar, zero_apply, add_zero, zero_add]
    ring
  have hzero : riesz (0 : WhiteLinear) = 0 :=
    map_zero (InnerProductSpace.toDual ℝ _).symm
  rw [← (affinePart 0 P.r).action_add S B P.withoutScalar P he,
    affine_action, hzero, smul_zero, S.M_zero]

/-- The free-wait closing word is an ordinary displacement followed by
the centered Wick product, up to explicit scalar phases. Moving the
quadratic-strength drift past the last quadratic translates its polynomial
by the exact residual displacement. -/
theorem Shear.closing_free_wait_centered {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (t : ℝ) {f : Amp} (hf : Amplitude f) (v : H.E) :
    let q := freeFlight t f
    let P := A.form (shift f)
    let R := A.form (shift q)
    let τ := -1 / c.hbar
    let a := configuration (R.drift (-τ))
    let b := freeFlight t (configuration (P.drift τ))
    let d := a + b
    let translated := R.quadraticPart.translated (shift d)
    let phase := Recognition.wave τ P.r * Recognition.wave (-τ) R.r * ordinaryPhase a b *
      Recognition.wave (-τ) translated.r
    ‖phase‖ = 1 ∧
      A.W S B (-q) ((S.fock c.hbar).free t (A.W S B f v)) =
        phase • S.displacement d (translated.withoutScalar.action S B (-τ)
          ((S.fock c.hbar).free t (P.quadraticPart.action S B τ v))) := by
  let q := freeFlight t f
  let P := A.form (shift f)
  let R := A.form (shift q)
  let τ := -1 / c.hbar
  let a := configuration (R.drift (-τ))
  let b := freeFlight t (configuration (P.drift τ))
  let d := a + b
  let translated := R.quadraticPart.translated (shift d)
  let phase := Recognition.wave τ P.r * Recognition.wave (-τ) R.r * ordinaryPhase a b *
    Recognition.wave (-τ) translated.r
  change ‖phase‖ = 1 ∧ _
  constructor
  · simp [phase, waveNorm, ordinaryPhase, Complex.norm_exp, Complex.mul_re]
  have ha : Amplitude a := config_valid _
  have hb : Amplitude b := freeFlight_valid t (config_valid _)
  have hInv (y : H.E) : (R.action S B τ).symm y = R.action S B (-τ) y := by
    apply (R.action S B τ).injective
    rw [LinearIsometryEquiv.apply_symm_apply, R.group, add_neg_cancel, R.action_zero]
  rw [A.closing_free_wait S B t hf v]
  change (R.action S B τ).symm ((S.fock c.hbar).free t (P.action S B τ v)) =
    phase • S.displacement d (translated.withoutScalar.action S B (-τ)
      ((S.fock c.hbar).free t (P.quadraticPart.action S B τ v)))
  rw [hInv, P.action_split S B τ, map_smul, map_smul, R.action_split S B (-τ),
    ← R.quadraticPart.action_M]
  change Recognition.wave τ P.r • (Recognition.wave (-τ) R.r •
    R.quadraticPart.action S B (-τ)
      (S.displacement a ((S.fock c.hbar).free t
        (S.displacement (configuration (P.drift τ)) (P.quadraticPart.action S B τ v))))) = _
  rw [S.free_displacement c.quantum t (config_valid _)]
  change Recognition.wave τ P.r • (Recognition.wave (-τ) R.r •
    R.quadraticPart.action S B (-τ)
      (S.displacement a (S.displacement b ((S.fock c.hbar).free t
        (P.quadraticPart.action S B τ v))))) = _
  rw [S.displacement_mul ha hb, map_smul, R.quadraticPart.action_translate S B (amplitude_add ha hb)]
  change Recognition.wave τ P.r • (Recognition.wave (-τ) R.r • (ordinaryPhase a b •
    S.displacement d (translated.action S B (-τ) _))) = _
  rw [translated.action_remove_scalar, map_smul]
  simp only [phase, smul_smul, mul_assoc]

/-- Scaling a valid kick scales the extracted coherent drift quadratically. -/
theorem Shear.wick_drift_smul {c : Constants} (A : Shear c) {f : Amp} (hf : Amplitude f)
    (b τ : ℝ) :
    (A.form (shift ((b : ℂ) • f))).drift τ = b ^ 2 • (A.form (shift f)).drift τ := by
  rw [shift_smul b hf, WickForm.drift, WickForm.drift,
    (A.moment_coeff b (shift f) (shift f) (shift f)).2.1]
  have he : riesz ((b ^ 2 : ℝ) • (A.form (shift f)).L) =
      (b ^ 2 : ℝ) • riesz (A.form (shift f)).L :=
    riesz_smul (A.form (shift f)).L (b ^ 2)
  rw [he, smul_comm]

/-- The purely quadratic Wick multiplier of a scaled kick is the fixed
quadratic multiplier run at the scaled parameter. -/
theorem Shear.wick_quadratic_smul {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {f : Amp} (hf : Amplitude f) (b τ : ℝ) (v : H.E) :
    (A.form (shift ((b : ℂ) • f))).quadraticPart.action S B τ v =
      (A.form (shift f)).quadraticPart.action S B (τ * b) v := by
  let P := (A.form (shift ((b : ℂ) • f))).quadraticPart
  let Q := (A.form (shift f)).quadraticPart
  have hp (n : ℕ) (a : Fin n → ℝ) : P.poly B n a = b * Q.poly B n a := by
    simp only [P, Q, WickForm.poly_eq, WickForm.quadraticPart, zero_apply, add_zero, shift_smul b hf]
    simp_rw [(A.moment_coeff b (shift f) _ _).1, ← Finset.mul_sum]
    ring
  refine tendsto_nhds_unique (P.tendsto S B τ v) ((Q.tendsto S B (τ * b) v).congr ?_)
  intro n
  rw [WickForm.step, WickForm.step, S.cylinder_apply, S.cylinder_apply]
  have hEq : Recognition.wave (τ * b) ∘ Q.poly B n = Recognition.wave τ ∘ P.poly B n := by
    funext a
    simp only [Function.comp_apply, hp, Recognition.wave, mul_assoc]
  rw [hEq]

end QG.Boson

namespace QG.Scalar.Fields

open ScalarModel Boson

/-- For either sign of the flight and strength, the extracted quadratic
phase moves the vacuum by at most a logarithmic factor times the strength.
This Hilbert-norm estimate uses only the Gaussian second moment. -/
theorem rareReturn_flight_quadratic_vac_bound {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) {f : Amp} (hf : Annular f) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ t b τ : ℝ, ∀ B : WhiteBasis,
      let q := freeFlight t ((L * b) • dilate L f)
      ‖(A.form (shift q)).quadraticPart.action S B τ S.vac - S.vac‖ ≤
        C * (rareReturn_annularLog δ L) ^ 4 * |τ| * |b| := by
  obtain ⟨δ, hδ, C, hC, hCost⟩ := rareReturn_flight_wick_cost A hf
  refine ⟨δ, hδ, 3 * C, by positivity, fun {L} hL t b τ B => ?_⟩
  let g := freeFlight t (dilate L f)
  let P := A.form (shift g)
  have hg : Amplitude g := freeFlight_valid t (dilate_valid hL hf.1)
  have hq : freeFlight t ((L * b) • dilate L f) = ((L * b : ℝ) : ℂ) • g := by
    funext k i
    simp only [g, freeFlight, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hUnit := hCost hL t L⁻¹ B
  rw [mul_inv_cancel₀ hL.ne', one_smul, abs_one, one_pow, abs_of_pos (inv_pos.mpr hL)] at hUnit
  have hMom : P.quadraticPart.moment B ≤ P.moment B := by
    have h0 : ‖(0 : WhiteLinear)‖ = 0 := ContinuousLinearMap.opNorm_zero
    simp only [WickForm.moment, WickForm.matrix, WickForm.quadraticPart, h0,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    linarith only [sq_nonneg ‖P.L‖, sq_nonneg P.r]
  dsimp only
  rw [hq, A.wick_quadratic_smul S B hg]
  calc
    _ ≤ Real.sqrt (P.quadraticPart.moment B) * |τ * (L * b)| :=
      P.quadraticPart.vac_bound S B _
    _ ≤ Real.sqrt (P.moment B) * |τ * (L * b)| :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMom) (abs_nonneg _)
    _ ≤ (C * (rareReturn_annularLog δ L)^4 * L⁻¹ * (1 + 1 + 1)) * |τ * (L * b)| :=
      mul_le_mul_of_nonneg_right hUnit (abs_nonneg _)
    _ = _ := by
      rw [abs_mul, abs_mul, abs_of_pos hL]
      field_simp [hL.ne']
      ring

end QG.Scalar.Fields
