import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWick
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentProbe

/-! Transport through the actual affine Wick twist and the full fixed probe. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Boson QG.Spectral Recognition
open private response_displacement_half_price from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentProbe
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private clipSpectrum clipMomentGraph_iff from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel

variable {H : Hilbert} {c : Constants} {x : Realized c}

private theorem wickForm_eq_of_coefficients {P R : WickForm}
    (hB : P.B = R.B) (hL : P.L = R.L) (hr : P.r = R.r) : P = R := by
  cases P
  cases R
  cases hB
  cases hL
  cases hr
  rfl

private theorem response_twist_as_quadratic (S : Sectors H) (a : Shear c) (B : WhiteBasis)
    {f : Amp} (hf : Amplitude f) (t : ℝ) (v : H.E) :
    let g := (1 / 2 : ℝ) • f
    let P := a.form (shift f)
    let Q := P.quadraticPart
    let R := Q.translated (shift g)
    let γ := wave t P.r / wave t R.r
    P.action S B t v =
      γ • (S.displacement g).symm (Q.action S B t (S.displacement g v)) ∧ ‖γ‖ = 1 := by
  intro g P Q R γ
  have hshift : shift g = (1 / 2 : ℝ) • shift f := by
    rw [show g = ((1 / 2 : ℝ) : ℂ) • f from by ext k i; simp [g, Complex.real_smul]]
    exact shift_smul _ hf
  have hSame : P.withoutScalar = R.withoutScalar := by
    refine wickForm_eq_of_coefficients rfl ?_ rfl
    ext u
    change P.L u = R.L u
    change 3 * a.A (shift f) (shift f) u = 0 + 2 * Q.B (shift g) u
    have hCoefficient : Q.B (shift g) u = (1 / 2 : ℝ) * Q.B (shift f) u := by
      rw [hshift]
      exact congrArg (fun l : realFrameSpace →L[ℝ] ℝ => l u)
        (Q.B.map_smul (1 / 2 : ℝ) (shift f))
    rw [hCoefficient]
    change 3 * a.A (shift f) (shift f) u = 0 + 2 * ((1 / 2) * (3 * a.A (shift f) (shift f) u))
    ring
  have hCov : Q.action S B t (S.displacement g v) = S.displacement g (R.action S B t v) :=
    Q.action_translate S B (line_valid hf (1 / 2)) t v
  have hTrans : (S.displacement g).symm (Q.action S B t (S.displacement g v)) = R.action S B t v := by
    rw [hCov, LinearIsometryEquiv.symm_apply_apply]
  have hn : wave t R.r ≠ 0 := fun h => by
    have he := congrArg norm h
    rw [waveNorm, norm_zero] at he
    exact one_ne_zero he
  constructor
  · rw [hTrans, P.action_remove_scalar, R.action_remove_scalar, ← hSame, smul_smul]
    change _ = (wave t P.r / wave t R.r * wave t R.r) • _
    rw [div_mul_cancel₀ _ hn]
  · simp only [γ, norm_div, waveNorm, div_self one_ne_zero]

private theorem response_quadratic_half_price (S : Sectors H) (a : Shear c) (B : WhiteBasis)
    {f : Amp} (hf : Amplitude f) (hf₀ : Amplitude (weightAmp (labelWeight 0) f)) (t : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power (1 / 2)) v z →
      (S.fock c.hbar).energy.graphBound (1 / 2)
        ((a.form (shift f)).quadraticPart.action S B t v) (C * ‖z‖) := by
  let E := (S.fock c.hbar).energy
  let Q := (a.form (shift f)).quadraticPart
  let U := (Q.action S B t).toLinearIsometry.toContinuousLinearMap
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨C, hC, hControl⟩ := a.quadratic_graphControl S B (S.energyScale c.quantum)
  let D := Real.exp ((C 1 * normAmp (weightAmp (labelWeight 0) f)) * |t|)
  have hD : 1 ≤ D :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (hC 1).le (Real.sqrt_nonneg _)) (abs_nonneg _))
  have hEnd (v z : H.E) (hz : Graph (E.power 1) v z) : E.graphBound 1 (U v) (D * ‖z‖) := by
    change E.graphBound 1 (Q.action S B t v) (D * ‖z‖)
    simpa only [Nat.cast_one] using (hControl f hf hf₀).action_bound hE 1 t (by exact_mod_cast hz)
  refine ⟨D, hD, fun {v z} hz => ?_⟩
  change E.graphBound (1 / 2) (U v) (D * ‖z‖)
  simpa only [one_mul] using powerGraphBoundInterpolate E E hE hE zero_le_one zero_le_one U
    (zero_le_one.trans hD) ((Q.action S B t).toLinearIsometry.norm_toContinuousLinearMap_le.trans hD)
    hEnd (1 / 2) (by constructor <;> norm_num) v z (by simpa only [one_mul] using hz)

/-- The full Wick twist of the cut field preserves the maximal clipped
moment with a half-energy correction. The phase and both conjugating
ordinary displacements are those of the literal Wick polynomial. -/
theorem response_wick_twist_clipped_moment (S : Sectors H) (a : Shear c) (B : WhiteBasis)
    {f : Amp} (hf : Amplitude f) (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f)) (t : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ D ≥ (0 : ℝ), ∀ {v z y : H.E},
      Graph ((S.fock c.hbar).energy.power (1 / 2)) v z → ResponseMomentGraph S 2 v y →
      ∃ q, ResponseMomentGraph S 2 ((a.form (shift f)).action S B t v) q ∧
        ‖q‖ ≤ C * ‖y‖ + D * ‖z‖ := by
  let g : Amp := (1 / 2 : ℝ) • f
  let P := a.form (shift f)
  let Q := P.quadraticPart
  let R := Q.translated (shift g)
  let γ := wave t P.r / wave t R.r
  have hg := line_valid hf (1 / 2)
  have hgW (m : ℕ) : Amplitude (weightAmp (labelWeight m) g) := by
    change Amplitude (weightAmp (labelWeight m) ((1 / 2 : ℝ) • f))
    rw [weightAmp_real_smul]
    exact line_valid (hfW m) _
  have hnW (m : ℕ) : Amplitude (weightAmp (labelWeight m) (-g)) := by
    rw [← neg_one_smul ℝ g, weightAmp_real_smul]
    exact line_valid (hgW m) _
  obtain ⟨C₀, hC₀, hgE⟩ := response_displacement_half_price (c := c) S hg (hgW 2)
  obtain ⟨D₀, hD₀, hgM⟩ := response_moment_displacement (c := c) S hg (hgW 1) (hgW 0)
  obtain ⟨D₁, hD₁, hnM⟩ := response_moment_displacement (c := c) S (amplitude_neg hg) (hnW 1) (hnW 0)
  obtain ⟨C₂, hC₂, hqE⟩ := response_quadratic_half_price S a B hf (hfW 0) t
  obtain ⟨C₁, hC₁, hqM⟩ := response_quadratic_clipped_moment S a B hf
    (response_contracted_amplitude_valid hf (hfW 0)) t
  have hC₀' := zero_le_one.trans hC₀
  have hC₁' := zero_le_one.trans hC₁
  have hC₂' := zero_le_one.trans hC₂
  refine ⟨C₁, hC₁, C₁ * D₀ + D₁ * (C₂ * C₀), by positivity, fun {v z y} hz hy => ?_⟩
  obtain ⟨z₀, hz₀, hz₀n⟩ := hgE hz
  obtain ⟨y₀, hy₀, hy₀n⟩ := hgM hz hy
  obtain ⟨z₂, hz₂, hz₂n⟩ := hqE hz₀
  obtain ⟨y₂, hy₂, hy₂n⟩ := hqM hy₀
  obtain ⟨q, hq, hqn⟩ := hnM hz₂ hy₂
  rw [← S.displacement_symm hg] at hq
  obtain ⟨hAct, hγ⟩ := response_twist_as_quadratic S a B hf t v
  change P.action S B t v = γ • (S.displacement g).symm (Q.action S B t (S.displacement g v)) at hAct
  change ‖γ‖ = 1 at hγ
  refine ⟨γ • q, ?_, ?_⟩
  · rw [hAct]
    apply (clipMomentGraph_iff S _ _).mpr
    exact graphMem.mpr (((clipSpectrum S).power 1).graph.smul_mem γ
      (graphMem.mp ((clipMomentGraph_iff S _ _).mp hq)))
  · rw [norm_smul, hγ, one_mul]
    calc
      _ ≤ ‖y₂‖ + D₁ * ‖z₂‖ := hqn
      _ ≤ C₁ * (‖y‖ + D₀ * ‖z‖) + D₁ * (C₂ * (C₀ * ‖z‖)) := by
        exact add_le_add (hy₂n.trans (mul_le_mul_of_nonneg_left hy₀n hC₁'))
          (mul_le_mul_of_nonneg_left (hz₂n.trans (mul_le_mul_of_nonneg_left hz₀n hC₂')) hD₁)
      _ = _ := by ring

/-- The actual fixed physical probe transports both maximal graphs with
one price independent of the incident spectral band and input vector. -/
theorem response_literal_probe_mixed_price (w : Field x) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (b : Label) {L : ℝ} (hL : 0 < L) :
    let f := responseProbe L (amplitude c.hbar b)
    ∃ C ≥ (1 : ℝ), ∀ {v z y : x.H.E},
      Graph ((S.fock c.hbar).energy.power (1 / 2)) v z → ResponseMomentGraph S 2 v y →
      ∃ p q,
        Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm (w.W f (x.J v))) p ∧
        ResponseMomentGraph S 2 (x.J.symm (w.W f (x.J v))) q ∧
        ‖p‖ + ‖q‖ ≤ C * (‖z‖ + ‖y‖) := by
  intro f
  have hfW (m : ℕ) := response_scaled_label_weight (c := c) b hL L⁻¹ m
  have hf : Amplitude f := (hfW 0).1
  obtain ⟨C, hC, D, hD, hTwist⟩ := response_wick_twist_clipped_moment S a B hf
    (fun m => (hfW m).2.1) (-1 / c.hbar)
  obtain ⟨A, hA, hHalf⟩ := response_literal_probe_half_price w a S B hx b hL
  obtain ⟨K, hK, hMoment⟩ := response_literal_probe_moment_of_twist w a S B hx b hL
  let N := A + C + D + K
  have hN : 1 ≤ N := by dsimp [N]; linarith only [hA, hC, hD, hK]
  refine ⟨N, hN, fun {v z y} hz hy => ?_⟩
  obtain ⟨p, hp, hpn⟩ := hHalf (x.J v) z (by simpa only [x.J.symm_apply_apply] using hz)
  obtain ⟨y', hy', hyn'⟩ := hTwist hz hy
  obtain ⟨q, hq, hqn⟩ := hMoment hz hy'
  refine ⟨p, q, hp, hq, ?_⟩
  calc
    _ ≤ A * ‖z‖ + (C * ‖y‖ + D * ‖z‖ + K * ‖z‖) :=
      add_le_add hpn (hqn.trans (add_le_add hyn' le_rfl))
    _ = (A + D + K) * ‖z‖ + C * ‖y‖ := by ring
    _ ≤ N * ‖z‖ + N * ‖y‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by dsimp [N]; linarith only [hC]) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (by dsimp [N]; linarith only [hA, hD, hK]) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Fields
