import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonCompensated
import QG.Scalar.Fields.Returns.Closing.RareReturnWickTranslation

/-! The compensated source and opening-jet term traverse one actual last kick. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The negative kick first undoes the ordinary displacement. The inverse
Wick action then has the original scalar, quadratic-strength drift, and
linear-strength quadratic, all evaluated on that same displaced input. -/
theorem rareReturn_closing_lastKick_factors {H : Hilbert} (S : Sectors H) (A : Shear c)
    (B : WhiteBasis) {q : Amp} (hq : Amplitude q) (b : ℝ) (v : H.E) :
    let τ := -1 / c.hbar
    let Q := A.form (shift q)
    A.W S B (-((b : ℂ) • q)) v =
      wave (-τ) (b^3 * Q.r) • S.M (b^2 • Q.drift (-τ))
        (Q.quadraticPart.action S B ((-τ)*b) (S.displacement (-((b : ℂ) • q)) v)) := by
  intro τ Q
  let r : Amp := (b : ℂ) • q
  let Qb := A.form (shift r)
  have hr : Amplitude r := amplitude_smul _ hq
  let u := S.displacement (-r) v
  have hInvert : A.W S B (-r) v = Qb.action S B (-τ) u := by
    apply (A.W S B r).injective
    rw [A.W_inv S B hr, A.W_apply, show A.twist S B (shift r) = Qb.action S B τ from rfl,
      Qb.group, add_neg_cancel, Qb.action_zero]
    exact (S.displacement_inv hr v).symm
  have hScalar : Qb.r = b^3 * Q.r := by
    change (A.form (shift ((b : ℂ) • q))).r = b^3 * (A.form (shift q)).r
    rw [shift_smul b hq]
    exact (A.moment_coeff b (shift q) 0 0).2.2
  change A.W S B (-r) v = _
  rw [hInvert, Qb.action_split, hScalar, A.wick_drift_smul hq, A.wick_quadratic_smul S B hq]

/-- The two compensated clock terms share the actual last kick, including
its ordered displacement and the phase of the free word. The subtracted
opening-jet term remains in the installed comoving frame. -/
theorem rareReturn_closing_shared_lastKick (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (T : ℝ) {L : ℝ} (hL : 0 < L)
    (b : ℝ) (phase : ℂ) (opening : x.H.E) (primitive : ℝ → x.H.E) :
    let t := L*T
    let τ := -1 / c.hbar
    let g := L • dilate L (amplitude c.hbar z)
    let q := freeFlight t g
    let Q := A.form (shift q)
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let V := U.trans D
    let Δ := D (x.F.free t (U opening) - U (x.F.free t opening))
    let C (v : x.H.E) := phase⁻¹ • V (A.W S B (-((b : ℂ) • q)) (V.symm v))
    let v := primitive 1 - primitive 0 + (b : ℂ) • Δ
    C (primitive 1 - primitive 0) + (b : ℂ) • (C Δ - Δ) =
      (phase⁻¹ * wave (-τ) (b^3 * Q.r)) • V (S.M (b^2 • Q.drift (-τ))
        (Q.quadraticPart.action S B ((-τ)*b) (S.displacement (-((b : ℂ) • q)) (V.symm v)))) -
        (b : ℂ) • Δ := by
  intro t τ g q Q U D V Δ C v
  have hq : Amplitude q := freeFlight_valid t (line_valid (dilate_valid hL hz.1) L)
  have hCombine : C (primitive 1 - primitive 0) + (b : ℂ) • (C Δ - Δ) = C v - (b : ℂ) • Δ := by
    simp only [C, v, map_add, map_smul, smul_add, smul_sub, smul_comm phase⁻¹ (b : ℂ)]
    abel
  rw [hCombine]
  simp only [C, rareReturn_closing_lastKick_factors S A B hq, Q, τ, map_smul, smul_smul]

/-- On the Hilbert norm, the actual last kick carries an approximation to
the shared input at exactly its incident cost. The original phase is used
on the approximant and the actual centre. -/
theorem rareReturn_closing_shared_lastKick_norm (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
    (L b : ℝ) (q : Amp) (phase : ℂ) (hPhase : ‖phase‖ = 1)
    (jet source model : x.H.E) :
    let V := (x.J.trans x.energyMap).trans (x.F.scaling L).symm
    let C (v : x.H.E) := phase⁻¹ • V (A.W S B (-((b : ℂ) • q)) (V.symm v))
    ‖(C source + (b : ℂ) • (C jet - jet)) - (C model - (b : ℂ) • jet)‖ =
      ‖source + (b : ℂ) • jet - model‖ := by
  intro V C
  have h : (C source + (b : ℂ) • (C jet - jet)) - (C model - (b : ℂ) • jet) =
      C (source + (b : ℂ) • jet - model) := by
    simp only [C, map_add, map_smul, map_sub, smul_add, smul_sub, smul_comm phase⁻¹ (b : ℂ)]
    abel
  rw [h]
  simp only [C, norm_smul, norm_inv, hPhase, inv_one, one_mul, LinearIsometryEquiv.norm_map]

end QG.Scalar.Fields
