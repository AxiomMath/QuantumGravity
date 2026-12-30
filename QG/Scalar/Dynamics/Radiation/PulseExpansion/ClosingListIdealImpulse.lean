import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFirstKickGraph
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord

/-! Exact moving labels and phase removal for the shear and free letters. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Fields
open private flight_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private innerPulseComoving_apply from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private def idealImpulseTranslated (A : Shear c) (L : ℝ) (a e : Amp) : WickForm :=
  (A.form (shift e)).translated (shift (dilate L a))

private def idealImpulseLabDrift (A : Shear c) (L : ℝ) (a e : Amp) : Amp :=
  configuration ((idealImpulseTranslated A L a e).drift (-1 / c.hbar))

/-- The actual outgoing comoving label, with both the incoming coherent
label and the translated Wick drift retained. -/
def idealImpulseExit (A : Shear c) (L : ℝ) (a e : Amp) : Amp :=
  dilate L⁻¹ (e + (dilate L a + idealImpulseLabDrift A L a e))

/-- The negative total action of the scalar Wick term and the two
ordered Weyl products. It depends on the labels alone. -/
def idealImpulseAngle (A : Shear c) (L : ℝ) (a e : Amp) : ℝ :=
  -((-1 / c.hbar) * (idealImpulseTranslated A L a e).r -
    (pairAmp (dilate L a) (idealImpulseLabDrift A L a e)).im -
    (pairAmp e (dilate L a + idealImpulseLabDrift A L a e)).im)

theorem idealImpulseExit_valid (A : Shear c) {L : ℝ} (hL : 0 < L)
    {a e : Amp} (ha : Amplitude a) (he : Amplitude e) :
    Amplitude (idealImpulseExit A L a e) :=
  dilate_valid (inv_pos.mpr hL)
    (amplitude_add he (amplitude_add (dilate_valid hL ha) (config_valid _)))

/-- The comoving quadratic generator of the phase-corrected kick, at unit
strength. The affine translation changes only its scalar and drift. -/
def idealImpulseQuadratic (A : Shear c) {L : ℝ} (hL : 0 < L) (g : Amp) : WickForm :=
  ((A.form (shift ((-1 / c.hbar : ℝ) • g))).quadraticPart).pullback (dilationFrame hL)

private theorem idealImpulse_cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem idealImpulse_ordinaryPhase (f g : Amp) :
    ordinaryPhase f g = cis (-(pairAmp f g).im) := by
  simp only [ordinaryPhase, cis, Complex.ofReal_neg, mul_neg, neg_mul]

/-- In the exact outgoing frame the full shear is only the pulled-back
quadratic. The formula holds for every incident vector. -/
theorem idealImpulse_exact {H : Hilbert} (A : Shear c) (S : Sectors H)
    (B : WhiteBasis) {L : ℝ} (hL : 0 < L) {a g : Amp}
    (ha : Amplitude a) (hg : Amplitude g) (b : ℝ) (u : H.E) :
    let e := (b : ℂ) • g
    (S.displacement (idealImpulseExit A L a e)).symm
      (cis (idealImpulseAngle A L a e) •
        (S.scaling L).symm (A.W S B e (S.scaling L (S.displacement a u)))) =
      (idealImpulseQuadratic A hL g).action S B b u := by
  intro e
  let s := dilate L a
  let P := idealImpulseTranslated A L a e
  let τ := -1 / c.hbar
  let d := idealImpulseLabDrift A L a e
  let out := idealImpulseExit A L a e
  let θ := τ * P.r - (pairAmp s d).im - (pairAmp e (s + d)).im
  have hs : Amplitude s := dilate_valid hL ha
  have he : Amplitude e := amplitude_smul _ hg
  have hd : Amplitude d := config_valid _
  have hOut : Amplitude out := idealImpulseExit_valid A hL ha he
  have hOutEq : dilate L out = e + (s + d) := dilate_inverse hL _
  have hW (v : H.E) : A.W S B e (S.displacement s v) =
      cis θ • S.displacement (e + (s + d)) (P.quadraticPart.action S B τ v) := by
    rw [A.W_apply, Shear.twist, WickForm.action_translate S B _ hs]
    change S.displacement e (S.displacement s (P.action S B τ v)) = _
    rw [P.action_split S B, map_smul, map_smul]
    change wave τ P.r • S.displacement e
      (S.displacement s (S.displacement d (P.quadraticPart.action S B τ v))) = _
    rw [S.displacement_mul hs hd, map_smul, S.displacement_mul he (amplitude_add hs hd),
      smul_smul, smul_smul, idealImpulse_ordinaryPhase, idealImpulse_ordinaryPhase]
    rw [show wave τ P.r = cis (τ * P.r) from rfl]
    simp only [θ, sub_eq_add_neg, idealImpulse_cis_add]
  have hQuad : (S.scaling L) ((idealImpulseQuadratic A hL g).action S B b u) =
      P.quadraticPart.action S B τ ((S.scaling L) u) := by
    unfold idealImpulseQuadratic
    apply (S.scaling L).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply, ← WickForm.action_pullback_dilation S B hL]
    change (S.scaling L).symm ((A.form (shift ((τ : ℂ) • g))).quadraticPart.action
      S B b (S.scaling L u)) =
      (S.scaling L).symm ((A.form (shift ((b : ℂ) • g))).quadraticPart.action
        S B τ (S.scaling L u))
    rw [A.wick_quadratic_smul S B hg τ b, A.wick_quadratic_smul S B hg b τ, mul_comm b τ]
  change (S.displacement out).symm
      (cis (-θ) • (S.scaling L).symm (A.W S B e (S.scaling L (S.displacement a u)))) = _
  rw [S.scaling_displacement hL ha, hW, ← hOutEq, ← hQuad, ← S.scaling_displacement hL hOut]
  simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
    ← idealImpulse_cis_add, neg_add_cancel, show cis 0 = 1 by simp [cis], one_smul]

/-- Unscaled-strength laboratory labels for the opening and closing shear. -/
def innerPulseImpulseEdge (T : ℝ) (f : Amp) (L : ℝ) : ℕ → Amp
  | 2 => L • dilate L f
  | _ => -freeFlight (L*T) (L • dilate L f)

theorem innerPulseImpulseEdge_valid {T L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) {j : ℕ} (hj : j = 2 ∨ j = 8) :
    Amplitude (innerPulseImpulseEdge T f L j) := by
  have h := line_valid (dilate_valid hL hf) L
  rcases hj with rfl | rfl
  · exact h
  · exact amplitude_neg (freeFlight_valid _ h)

private theorem innerPulseImpulseEdge_mul (f : Amp) (L b : ℝ) :
    (b : ℂ) • (L • dilate L f) = (L*b) • dilate L f := by
  change (b : ℂ) • ((L : ℂ) • dilate L f) = ((L*b : ℝ) : ℂ) • dilate L f
  rw [smul_smul, Complex.ofReal_mul, mul_comm]

/-- Slots 2 and 8 are their own phase-corrected quadratic models. -/
theorem innerPulseImpulse_exact (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (V : Fin 2 → ℝ → Unitary x.H x.H)
    (T : ℝ) {f : Amp} (hf : Amplitude f) {L : ℝ} (hL : 0 < L) (b : ℝ)
    (labels : ℕ → Amp) (angle : ℕ → ℝ) {j : ℕ} (hj : j = 2 ∨ j = 8)
    (ha : Amplitude (labels j)) (u : x.H.E)
    (hExit : labels (j + 1) = idealImpulseExit A L (labels j)
      ((b : ℂ) • innerPulseImpulseEdge T f L j))
    (hAngle : angle j = idealImpulseAngle A L (labels j)
      ((b : ℂ) • innerPulseImpulseEdge T f L j)) :
    idealMovingLetter S (innerPulseLetter x A S B V T f L b) labels angle j u =
      (idealImpulseQuadratic A hL (innerPulseImpulseEdge T f L j)).action S B b u := by
  have h := idealImpulse_exact A S B hL ha (innerPulseImpulseEdge_valid (T := T) hL hf hj) b u
  dsimp only at h
  rw [idealMovingLetter, hExit, hAngle]
  have hScale (v : x.H.E) : x.F.scaling L v = S.scaling L v := by rw [hF]; rfl
  have hInvScale (v : x.H.E) : (x.F.scaling L).symm v = (S.scaling L).symm v := by rw [hF]; rfl
  rcases hj with rfl | rfl
  · simpa only [innerPulseLetter, innerPulseComoving_apply, hScale, hInvScale,
      innerPulseImpulseEdge, innerPulseImpulseEdge_mul] using h
  · simpa only [innerPulseLetter, innerPulseComoving_apply, rareReturnOutgoingClosingLast,
      hScale, hInvScale, innerPulseImpulseEdge, smul_neg, ← flight_smul,
      innerPulseImpulseEdge_mul] using h

/-- The signed free wait carries the entering label by free flight and
needs no scalar correction. Its model and its zero-strength letter coincide. -/
theorem innerPulseWait_exact (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (V : Fin 2 → ℝ → Unitary x.H x.H)
    (T : ℝ) (f : Amp) (L b : ℝ) (labels : ℕ → Amp) (angle : ℕ → ℝ)
    (ha : Amplitude (labels 5)) (hExit : labels 6 = freeFlight T (labels 5))
    (hAngle : angle 5 = 0) (u : x.H.E) :
    idealMovingLetter S (innerPulseLetter x A S B V T f L b) labels angle 5 u =
      x.F.free T u := by
  rw [idealMovingLetter, show (5 + 1 : ℕ) = 6 by decide, hExit, hAngle]
  simp only [innerPulseLetter, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    translations_time, hF, S.free_displacement c.quantum T ha, LinearIsometryEquiv.symm_apply_apply]

end QG.Scalar.Dynamics.Radiation
