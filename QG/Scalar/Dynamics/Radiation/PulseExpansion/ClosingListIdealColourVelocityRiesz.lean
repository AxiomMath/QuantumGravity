import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift

/-! Riesz representation of the ordinary velocity in the screened amplitude space. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering QG.Scalar.Barriers.ApertureCoherentLift
open private idealColourPower_one_add idealColourPower_smul idealColourPolar_smul from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourPolar_add_left idealColourPower_norm_one idealColourPower_norm_two from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private def idealColourVelocityBra (S : Sectors H) (R : Op H) (X a : Amp) : ℂ :=
  ⟪idealColourPolar S a X, R (datedGapPower S 1 X)⟫_ℂ +
    ⟪datedGapPower S 1 a, R (datedGapPower S 2 X)⟫_ℂ

private theorem idealColourVelocityBra_add (S : Sectors H) (R : Op H) {X a b : Amp}
    (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b) :
    idealColourVelocityBra S R X (a+b) = idealColourVelocityBra S R X a + idealColourVelocityBra S R X b := by
  unfold idealColourVelocityBra
  rw [idealColourPolar_add_left S ha hb hX, idealColourPower_one_add S ha hb, inner_add_left, inner_add_left]
  abel

private theorem idealColourVelocityBra_smul (S : Sectors H) (R : Op H) {X a : Amp}
    (hX : Amplitude X) (ha : Amplitude a) (z : ℂ) :
    idealColourVelocityBra S R X (z • a) = conj z * idealColourVelocityBra S R X a := by
  simp only [idealColourVelocityBra, idealColourPolar_smul S z ha hX, idealColourPower_smul S z 1 ha,
    pow_one, inner_smul_left, mul_add]

private theorem idealColourVelocityBra_congr (S : Sectors H) (R : Op H) {X a b : Amp}
    (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b) (h : a =ᵐ[volume] b) :
    idealColourVelocityBra S R X a = idealColourVelocityBra S R X b := by
  have hSum : a+X =ᵐ[volume] b+X := h.add EventuallyEq.rfl
  unfold idealColourVelocityBra idealColourPolar datedGapPower
  rw [S.expVec_congr (amplitude_add ha hX) (amplitude_add hb hX) hSum, S.expVec_congr ha hb h]

private theorem idealColourVelocityBra_norm (S : Sectors H) (R : Op H) {X a : Amp}
    (hX : Amplitude X) (ha : Amplitude a) :
    ‖idealColourVelocityBra S R X a‖ ≤ (3*‖R‖*(normAmp X)^2) * normAmp a := by
  unfold idealColourVelocityBra
  have h₁ := R.le_opNorm (datedGapPower S 1 X)
  have h₂ := R.le_opNorm (datedGapPower S 2 X)
  rw [idealColourPower_norm_one S hX] at h₁
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left (idealColourPower_norm_two S hX) (norm_nonneg R))
  calc
    _ ≤ ‖⟪idealColourPolar S a X, R (datedGapPower S 1 X)⟫_ℂ‖ +
        ‖⟪datedGapPower S 1 a, R (datedGapPower S 2 X)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖idealColourPolar S a X‖ * ‖R (datedGapPower S 1 X)‖ +
        ‖datedGapPower S 1 a‖ * ‖R (datedGapPower S 2 X)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ (2*normAmp a*normAmp X)*(‖R‖*normAmp X) + normAmp a*(‖R‖*(normAmp X)^2) := by
      rw [idealColourPower_norm_one S ha]
      exact add_le_add (mul_le_mul (idealColourPolar_norm S ha hX) h₁ (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
        (mul_le_mul_of_nonneg_left h₂' (Real.sqrt_nonneg _))
    _ = _ := by ring

private theorem idealColourVelocityBra_rep (S : Sectors H) (R : Op H) {X : Amp} (hX : Amplitude X) :
    ∃ f, Amplitude f ∧ normAmp f ≤ 3*‖R‖*(normAmp X)^2 ∧
      ∀ {a : Amp}, Amplitude a → pairAmp a f = idealColourVelocityBra S R X a := by
  let rep (u : OneParticle) : Amp := frameRep (u : RealFrameAmbient)
  have hrep (u : OneParticle) : Amplitude (rep u) := rep_valid u
  have hpoint (u : OneParticle) : point (hrep u) = u :=
    Subtype.ext (frameRep_ext (frameRep_ampLp (hrep u)))
  have hnorm (u : OneParticle) : normAmp (rep u) = ‖u‖ := by
    rw [← ampLp_norm (hrep u)]
    exact congrArg norm (congrArg Subtype.val (hpoint u))
  let F : OneParticle →ₗ[ℂ] ℂ := {
    toFun u := conj (idealColourVelocityBra S R X (rep u))
    map_add' u v := by
      change conj (idealColourVelocityBra S R X (rep (u+v))) = _
      have h : rep (u+v) =ᵐ[volume] rep u + rep v := frameRep_add _ _
      rw [idealColourVelocityBra_congr S R hX (hrep _) (amplitude_add (hrep u) (hrep v)) h,
        idealColourVelocityBra_add S R hX (hrep u) (hrep v), map_add]
    map_smul' z u := by
      change conj (idealColourVelocityBra S R X (rep (z • u))) = z * conj (idealColourVelocityBra S R X (rep u))
      have h : rep (z • u) =ᵐ[volume] z • rep u := frameRep_smul _ _
      rw [idealColourVelocityBra_congr S R hX (hrep _) (amplitude_smul _ (hrep u)) h,
        idealColourVelocityBra_smul S R hX (hrep u), map_mul, Complex.conj_conj] }
  let C := 3*‖R‖*(normAmp X)^2
  have hF (u : OneParticle) : ‖F u‖ ≤ C * ‖u‖ := by
    change ‖conj (idealColourVelocityBra S R X (rep u))‖ ≤ _
    rw [Complex.norm_conj, ← hnorm u]
    exact idealColourVelocityBra_norm S R hX (hrep u)
  let L := F.mkContinuous C hF
  let f := (InnerProductSpace.toDual ℂ OneParticle).symm L
  have hL : ‖L‖ ≤ C := F.mkContinuous_norm_le (by positivity) hF
  refine ⟨rep f, hrep f, ?_, ?_⟩
  · rw [hnorm, show ‖f‖ = ‖L‖ from (InnerProductSpace.toDual ℂ OneParticle).symm.norm_map L]
    exact hL
  · intro a ha
    have hEval : ⟪f, point ha⟫_ℂ = F (point ha) := InnerProductSpace.toDual_symm_apply
    have he : rep (point ha) =ᵐ[volume] a := frameRep_ampLp ha
    rw [← point_inner ha (hrep f), hpoint, ← inner_conj_symm (𝕜 := ℂ) (point ha) f, hEval]
    change conj (conj (idealColourVelocityBra S R X (rep (point ha)))) = _
    rw [Complex.conj_conj]
    exact idealColourVelocityBra_congr S R hX (hrep _) ha he

/-- The ordinary displacement velocity that cancels the linear colour term. -/
def idealColourVelocity (S : Sectors H) (c : Constants) (R : Op H) {X : Amp} (hX : Amplitude X) : Amp :=
  (-Complex.I / (c.hbar : ℂ)) • (idealColourVelocityBra_rep S R hX).choose

/-- The Riesz velocity is a screened amplitude. -/
theorem idealColourVelocity_amplitude (S : Sectors H) (c : Constants) (R : Op H) {X : Amp} (hX : Amplitude X) :
    Amplitude (idealColourVelocity S c R hX) :=
  amplitude_smul _ (idealColourVelocityBra_rep S R hX).choose_spec.1

/-- The velocity satisfies the original amplitude norm bound, with a uniform numerical constant. -/
theorem idealColourVelocity_norm (S : Sectors H) (c : Constants) (R : Op H) {X : Amp} (hX : Amplitude X) :
    normAmp (idealColourVelocity S c R hX) ≤ (4/c.hbar)*‖R‖*(normAmp X)^2 := by
  let d := idealColourVelocityBra_rep S R hX
  let f := d.choose
  have hf : Amplitude f := d.choose_spec.1
  rw [← ampLp_norm (idealColourVelocity_amplitude S c R hX)]
  change ‖ampLp ((-Complex.I / (c.hbar : ℂ)) • f)‖ ≤ _
  rw [ampLp_smul _ hf, norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg c.quantum.le, ampLp_norm hf]
  calc
    _ ≤ (1/c.hbar)*(3*‖R‖*(normAmp X)^2) := mul_le_mul_of_nonneg_left d.choose_spec.2.1 (by positivity [c.quantum])
    _ = (3/c.hbar)*‖R‖*(normAmp X)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) c.quantum.le) (norm_nonneg _)) (sq_nonneg _)

private theorem idealColourVelocity_pair (S : Sectors H) (c : Constants) (R : Op H) {X a : Amp}
    (hX : Amplitude X) (ha : Amplitude a) :
    pairAmp a (idealColourVelocity S c R hX) = (-Complex.I / (c.hbar : ℂ)) * idealColourVelocityBra S R X a := by
  rw [idealColourVelocity, pair_smul_right, (idealColourVelocityBra_rep S R hX).choose_spec.2.2 ha]

private theorem idealColourLinearSymbol_bra (S : Sectors H) {R : Op H} (hR : IsSelfAdjoint R)
    (X a b : Amp) : idealColourLinearSymbol S R X a b =
      idealColourVelocityBra S R X a + conj (idealColourVelocityBra S R X b) := by
  have hSym (x y : H.E) : ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR x y
  unfold idealColourLinearSymbol idealColourVelocityBra
  rw [map_add, inner_conj_symm, inner_conj_symm, hSym, hSym]
  abel

/-- For the original signed scale `κ = -1/ℏ`, this is exactly the linear symbol
of the ordinary displacement Stone action. -/
theorem idealColourVelocity_symbol (S : Sectors H) (c : Constants) {R : Op H} (hR : IsSelfAdjoint R)
    {X a b : Amp} (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b) :
    idealColourLinearSymbol S R X a b = idealColourStoneSymbol c (idealColourVelocity S c R hX) a b := by
  rw [idealColourLinearSymbol_bra S hR]
  unfold idealColourStoneSymbol
  rw [idealColourVelocity_pair S c R hX ha, ← pair_conj b, idealColourVelocity_pair S c R hX hb,
    map_mul, map_div₀, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
    show (-1/c.hbar : ℝ)⁻¹ = -c.hbar by rw [inv_div]; ring, Complex.ofReal_neg]
  field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne']
  ring_nf
  simp [Complex.I_sq]

end QG.Scalar.Dynamics.Radiation
