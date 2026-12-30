import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
import QG.Scalar.Fields.Operators.Frequency
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The exact affine center after an amplitude-L annular kick. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_annular_label_weight response_annular_budget_bounds
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private undilated_configuration_support weighted_configuration_band
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private shift_support normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private square_weight_smul from QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation

variable {H : Hilbert} {c : Constants}

/-- The coherent label including the deterministic translation of the
    exact affine Wick factor. Its physical displacement has strength L. -/
def responseLargeKickCenterLabel (a : Shear c) {L : ℝ} (hL : 0 < L) (f : Amp) : Amp :=
  f + (L⁻¹ : ℂ) • configuration ((dilationFrame hL).symm
    ((a.form (shift (dilate L (L • f)))).drift (-1 / c.hbar)))

/-- The quadratic residual after the exact affine drift is included in
    the coherent center. Its white arguments are in the comoving frame. -/
def responseLargeKickQuadratic (a : Shear c) {L : ℝ} (hL : 0 < L) (f : Amp) : WickForm :=
  ((a.form (shift (dilate L (L • f)))).quadraticPart).pullback (dilationFrame hL)

/-- Exact factorization of the amplitude-L cut kick on every scaled
    column into the displaced center and the pure quadratic residual. -/
theorem response_large_kick_displaced_center (a : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    let F := responseLargeKickCenterLabel a hL f
    let Q := responseLargeKickQuadratic a hL f
    Amplitude F ∧ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ v : H.E,
      a.W S B (dilate L (L • f)) (S.scaling L v) =
        ζ • S.scaling L (S.displacement (L • F) (Q.action S B (-1 / c.hbar) v)) := by
  let g := dilate L (L • f)
  let P := a.form (shift g)
  let τ := -1 / c.hbar
  let d := (dilationFrame hL).symm (P.drift τ)
  let F := responseLargeKickCenterLabel a hL f
  let Q := responseLargeKickQuadratic a hL f
  have hF : Amplitude F := amplitude_add hf (amplitude_smul _ (config_valid d))
  have hg : Amplitude (L • f) := line_valid hf L
  have hCenter : (L : ℝ) • F = L • f + configuration d := by
    change (L : ℂ) • (f + (L⁻¹ : ℂ) • configuration d) = _
    rw [smul_add, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_smul]
    rfl
  let ζ := wave τ P.r * ordinaryPhase (L • f) (configuration d)
  have hζ : ‖ζ‖ = 1 := by
    rw [norm_mul, waveNorm, one_mul]
    simp [ordinaryPhase, Complex.norm_exp, Complex.mul_re]
  refine ⟨hF, ζ, hζ, fun v => ?_⟩
  have hQuad : P.quadraticPart.action S B τ (S.scaling L v) =
      S.scaling L (Q.action S B τ v) := by
    symm
    exact WickForm.action_dilation S B hL Q P.quadraticPart (fun _ _ => rfl) (fun _ => rfl) rfl τ v
  have hDrift : dilationFrame hL d = P.drift τ := (dilationFrame hL).apply_symm_apply _
  rw [a.W_apply]
  change S.displacement g (P.action S B τ (S.scaling L v)) = _
  rw [P.action_split S B τ, map_smul, hQuad, ← hDrift, ← S.scaling_M hL,
    ← S.scaling_displacement hL hg]
  change wave τ P.r • S.scaling L (S.displacement (L • f)
    (S.displacement (configuration d) (Q.action S B τ v))) = _
  rw [S.displacement_mul hg (config_valid d), map_smul, smul_smul, hCenter]

/-- The physical first kick has the same exact center and the same
    quadratic residual after pulling back the installed field map. -/
theorem response_large_first_kick_displaced_center {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    let F := responseLargeKickCenterLabel a hL f
    let Q := responseLargeKickQuadratic a hL f
    Amplitude F ∧ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ v : x.H.E,
      x.J.symm (w.W (dilate L (L • f)) (x.J (S.scaling L v))) =
        ζ • S.scaling L (S.displacement (L • F) (Q.action S B (-1 / c.hbar) v)) := by
  obtain ⟨hF, ζ, hζ, ha⟩ := response_large_kick_displaced_center a S B hL hf
  refine ⟨hF, ζ, hζ, fun v => ?_⟩
  rw [field_action x a S B hx w (dilate_valid hL (line_valid hf L)), x.J.symm_apply_apply]
  exact ha v

private theorem response_weightAmp_add (p : Space3 → ℝ) (f g : Amp) :
    weightAmp p (f+g) = weightAmp p f + weightAmp p g := by
  funext k i
  simp only [weightAmp, Pi.add_apply, smul_add]

private theorem response_normAmp_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    normAmp (f+g) ≤ normAmp f + normAmp g := by
  rw [← ampLp_norm (amplitude_add hf hg), ampLp_add hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
  exact norm_add_le _ _

/-- Every label weight of the shifted annular center has a fixed power
    of the annular logarithm as a bound. -/
theorem response_large_annular_center_weights
    (a : Shear c) (B : WhiteBasis) {f : Amp} (hf : Annular f) (m : ℕ) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L),
      let F := responseLargeKickCenterLabel a hL f
      Amplitude (weightAmp (labelWeight m) F) ∧
        normAmp (weightAmp (labelWeight m) F) ≤ C * rareReturn_annularLog δ L ^ (m+6) := by
  obtain ⟨δ, M, hδ, hδM, hSupport⟩ := hf.2.2
  have hM : 0 ≤ M := (hδ.trans hδM).le
  obtain ⟨C, hC, hDrift⟩ := rareReturn_annular_drift a hδ hM
  let τ := -1 / c.hbar
  let K := 2 * normAmp f
  let A := 2 + 2/δ + (4*Real.pi/3) + 2*(1+M)
  let D := 3 * C * |τ| * K^2
  let T := normAmp (weightAmp (labelWeight m) f)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity [Real.pi_pos]
  refine ⟨δ, hδ, T + D*(2*A)^(m+6) + 1, by positivity, ?_⟩
  intro L hL
  let g := dilate L (L • f)
  let P := a.form (shift g)
  let F := responseLargeKickCenterLabel a hL f
  let d := (dilationFrame hL).symm (P.drift τ)
  let H := rareReturn_annularLog δ L
  let r := δ/(2*H)
  let R := 2*(1+M)*H
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hg : Amplitude g := dilate_valid hL (line_valid hf.1 L)
  have hs := shift_support hg (by
    intro k hk
    have hz : f (L • k) = 0 := by
      apply hSupport
      rw [Set.mem_Icc, norm_smul, Real.norm_of_nonneg hL.le]
      intro hn
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hn.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hn.2)⟩
    funext i
    simp [g, dilate, hz])
  obtain ⟨hSup, hNorm⟩ := (hDrift hL (shift g) B hs τ 0).1
  have he : r/L = δ/(2*L*H) := by dsimp [r]; rw [div_div]; ring_nf
  have hSup' : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep (P.drift τ) k = 0 := by
    simpa only [he, P, R, H] using hSup
  obtain ⟨hw, hwn⟩ := weighted_configuration_band m hr hR (undilated_configuration_support hL hSup')
  have hShift : ‖shift g‖ ≤ L*K := by
    have h := shift_bound hg
    have he : g = L • dilate L f := dilate_smul_amp L L f
    have hn : normAmp (L • dilate L f) = L * normAmp f := by
      simpa only [mul_one, abs_of_pos hL] using normAmp_strength hL hf.1 1
    rw [he, hn] at h
    rw [he]
    calc
      _ ≤ 2 * (L * normAmp f) := h
      _ = L * K := by dsimp [K]; ring
  have hd : ‖d‖ ≤ D * H^4 * L := by
    rw [show ‖d‖ = ‖P.drift τ‖ from (dilationFrame hL).symm.norm_map _]
    refine hNorm.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hShift 2) (by positivity)).trans_eq ?_)
    dsimp only [D, H]
    field_simp
  have hBudget := (response_annular_budget_bounds hδ hM hH m).2
  have hProd : ((1+R)^m * (1+r^(-3/4 : ℝ))) * H^4 ≤ (2*A*H)^(m+6) := by
    refine le_trans ?_ hBudget
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right hR) (Nat.le_succ m)) (by positivity))
      (by positivity)
  let w := weightAmp (labelWeight m) (configuration d)
  have hf' := response_annular_label_weight hf m
  have hW : weightAmp (labelWeight m) F =
      weightAmp (labelWeight m) f + (L⁻¹ : ℂ) • w := by
    dsimp only [F, responseLargeKickCenterLabel, w, d, P, g, τ]
    rw [response_weightAmp_add, square_weight_smul]
  change Amplitude (weightAmp (labelWeight m) F) ∧ _
  rw [hW]
  have hScaled : Amplitude ((L⁻¹ : ℂ) • w) := amplitude_smul _ hw
  refine ⟨amplitude_add hf' hScaled, (response_normAmp_add hf' hScaled).trans ?_⟩
  rw [← ampLp_norm hScaled, ampLp_smul _ hw, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hL.le, ampLp_norm hw]
  have hDn : L⁻¹ * normAmp w ≤ D*(2*A*H)^(m+6) := by
    calc
      _ ≤ L⁻¹ * ((1+R)^m * (1+r^(-3/4 : ℝ)) * ‖d‖) :=
        mul_le_mul_of_nonneg_left hwn (inv_nonneg.mpr hL.le)
      _ ≤ L⁻¹ * ((1+R)^m * (1+r^(-3/4 : ℝ)) * (D*H^4*L)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity))
          (inv_nonneg.mpr hL.le)
      _ = D * (((1+R)^m * (1+r^(-3/4 : ℝ))) * H^4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hProd hD
  change T + L⁻¹ * normAmp w ≤ (T+D*(2*A)^(m+6)+1) * H^(m+6)
  rw [mul_pow, ← mul_assoc] at hDn
  exact (add_le_add (le_mul_of_one_le_right hT (one_le_pow₀ hH)) hDn).trans (by
    rw [add_mul, add_mul, one_mul]
    exact le_add_of_nonneg_right (by positivity))

private theorem response_weight_le_of_weight {f : Amp} (hf : Amplitude f)
    {p q : Space3 → ℝ} (hp : Measurable p) (hq : Amplitude (weightAmp q f))
    (h : ∀ k, |p k| ≤ |q k|) :
    Amplitude (weightAmp p f) ∧ normAmp (weightAmp p f) ≤ normAmp (weightAmp q f) := by
  let g := weightAmp p f
  let G := weightAmp q f
  have hDom (k : Space3) (i : Component) : ‖g k i‖ ≤ ‖G k i‖ := by
    simp only [g, G, weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)
  have hg : Amplitude g := by
    refine ⟨fun i => (hq.1 i).mono ?_ (Eventually.of_forall fun k => hDom k i), ?_⟩
    · exact hp.complex_ofReal.aestronglyMeasurable.smul (hf.1 i).aestronglyMeasurable
    · filter_upwards [hf.2] with k hk using screen_smul (p k : ℂ) hk
  exact ⟨hg, normAmp_le_of_component_le hg hq hDom⟩

private theorem response_center_square_label_bound {f : Amp} (hf : Amplitude f) (m : ℕ)
    (hw : Amplitude (weightAmp (labelWeight (m+2)) f)) :
    Amplitude (weightAmp (labelWeight m) (responseSquareLinearLabel f)) ∧
      normAmp (weightAmp (labelWeight m) (responseSquareLinearLabel f)) ≤
        normAmp (weightAmp (labelWeight (m+2)) f) := by
  let p (k : Space3) := labelWeight m k * ‖k‖^2
  have hp : Measurable p := (LabelBounds.measurable_labelWeight m).mul (measurable_norm.pow_const 2)
  have hpq (k : Space3) : |p k| ≤ |labelWeight (m+2) k| := by
    have hp₀ : 0 ≤ p k := by dsimp [p, labelWeight]; positivity
    rw [abs_of_nonneg hp₀, abs_of_nonneg (by dsimp [labelWeight]; positivity)]
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg k) (le_add_of_nonneg_left zero_le_one) 2)
      (show 0 ≤ labelWeight m k from by dsimp [labelWeight]; positivity)
    exact h.trans_eq (by rw [labelWeight, labelWeight, pow_add]; ring)
  obtain ⟨hW, hWn⟩ := response_weight_le_of_weight hf hp hw hpq
  have hEq : weightAmp (labelWeight m) (responseSquareLinearLabel f) =
      Complex.I • weightAmp p f := by
    rw [responseSquareLinearLabel, square_weight_smul]
    congr 1
    funext k i
    simp only [p, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hEq]
  refine ⟨amplitude_smul _ hW, ?_⟩
  rw [← ampLp_norm (amplitude_smul _ hW), ampLp_smul _ hW, norm_smul,
    Complex.norm_I, one_mul, ampLp_norm hW]
  exact hWn

private theorem response_annular_log_rpow {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, rareReturn_annularLog δ L ^ m ≤ C * L^ε := by
  let a := 1 + 2/δ
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : Tendsto (fun L : ℝ => 2 + a*L) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 (tendsto_id.const_mul_atTop ha)
  have hLittle := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hε).def zero_lt_one
  refine ⟨(2+a)^ε, Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hL.eventually hLittle,
    (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop (1 : ℝ))]
    with L hL₁ hL₂ hL₃
  change 1 ≤ Real.log (2+a*L) at hL₃
  have hLog₀ : 0 ≤ Real.log (2+a*L) := zero_le_one.trans hL₃
  have hSqrt : Real.sqrt (Real.log (2+a*L)) ≤ Real.log (2+a*L) :=
    Real.sqrt_le_iff.mpr ⟨hLog₀, by nlinarith [mul_nonneg hLog₀ (sub_nonneg.mpr hL₃)]⟩
  have hArg : 0 < 2+a*L := by positivity
  simp only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hLog₀ m),
    Real.norm_of_nonneg (Real.rpow_nonneg hArg.le _), one_mul] at hL₂
  calc
    _ ≤ Real.log (2+a*L)^m :=
      pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hL₃ hSqrt) _
    _ ≤ (2+a*L)^ε := hL₂
    _ ≤ ((2+a)*L)^ε := Real.rpow_le_rpow hArg.le (by nlinarith) hε.le
    _ = _ := Real.mul_rpow (by positivity) (zero_le_one.trans hL₁)

/-- The exact displaced moment bound at amplitude L retains the linear
    cross term. The entering residual graphs may have any radius R. The
    constant depends on the fixed annulus, moment order and ε. -/
theorem response_large_annular_kick_square_moment {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f : Amp} (hf : Annular f) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) {R A : ℝ}, 1 ≤ R → 0 ≤ A →
      let F := responseLargeKickCenterLabel a hL f
      let Q := responseLargeKickQuadratic a hL f
      ∀ v : x.H.E, (∀ p ∈ Set.Icc (0 : ℝ) (2 * (N : ℝ)),
        (S.fock c.hbar).energy.graphBound p (Q.action S B (-1 / c.hbar) v) (A * R^p)) →
        ∃ z, Graph (responseSquareMoment S (responseCoherentSquareCenter F) N)
          (x.J.symm (w.W (dilate L (L • f)) (x.J (S.scaling L v)))) z ∧
          ‖z‖ ≤ A * (((L^2)⁻¹ * (c.hbar^2)⁻¹) * R^2 +
            (C * L^(ε-1)) * R^(1/2 : ℝ))^N := by
  obtain ⟨K, hK, hMoment⟩ := response_dilated_centered_square_moment (c := c) S N
  obtain ⟨δ, hδ, D, hD, hW⟩ := response_large_annular_center_weights a B hf (2*N+2)
  obtain ⟨T, hT, hLog⟩ := response_annular_log_rpow hδ hε (2*N+2+6)
  obtain ⟨_, _, _, _, hW₃⟩ := response_large_annular_center_weights a B hf 3
  refine ⟨K*(D*T), by positivity, ?_⟩
  filter_upwards [hLog] with L hLogL
  intro hL R A hR hA
  dsimp only
  intro v hRes
  let F := responseLargeKickCenterLabel a hL f
  let Q := responseLargeKickQuadratic a hL f
  obtain ⟨hF, ζ, hζ, hEq⟩ := response_large_first_kick_displaced_center w a S B hx hL hf.1
  obtain ⟨hw, hwn⟩ := hW hL
  obtain ⟨hLinear, hLinearN⟩ := response_center_square_label_bound hF (2*N) hw
  have hSquare : Amplitude (weightAmp (fun k => ‖k‖^(2 : ℕ)) F) := by
    refine (response_weight_le_of_weight hF (measurable_norm.pow_const 2) hw (fun k => ?_)).1
    have hK₀ : 0 ≤ ‖k‖ := norm_nonneg _
    have hP : ‖k‖^2 ≤ (1+‖k‖)^2 :=
      pow_le_pow_left₀ hK₀ (le_add_of_nonneg_left zero_le_one) 2
    have hM : 2 ≤ 2*N+2 := Nat.le_add_left _ _
    have hH : 1 ≤ 1+‖k‖ := le_add_of_nonneg_right hK₀
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by dsimp [labelWeight]; positivity)]
    change ‖k‖^2 ≤ (1+‖k‖)^(2*N+2) * (1+‖k‖^(-3/4 : ℝ))
    exact (hP.trans (pow_le_pow_right₀ hH hM)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  obtain ⟨z, hz, hzn⟩ := hMoment hL hR hF hSquare (hW₃ hL).1 hLinear hA hRes
  change Graph _ (S.scaling L (S.displacement (L • F) (Q.action S B (-1 / c.hbar) v))) z at hz
  refine ⟨ζ • z, ?_, ?_⟩
  · rw [hEq]
    exact graphMem.mpr ((responseSquareMoment S _ N).graph.smul_mem ζ (graphMem.mp hz))
  · rw [norm_smul, hζ, one_mul]
    have hCost : normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel F)) ≤ D*T*L^ε :=
      (hLinearN.trans (hwn.trans (mul_le_mul_of_nonneg_left hLogL hD.le))).trans_eq (by ring)
    have hLin : L⁻¹ * K * normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel F)) ≤
        K*(D*T)*L^(ε-1) := by
      refine (mul_le_mul_of_nonneg_left hCost (by positivity)).trans_eq ?_
      rw [Real.rpow_sub hL, Real.rpow_one, div_eq_mul_inv]
      ring
    have hWeight : 0 ≤ normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel F)) :=
      Real.sqrt_nonneg _
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    refine hzn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hA)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hLin (by positivity))

end QG.Scalar.Fields
