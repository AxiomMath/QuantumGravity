import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalCollision
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance

/-! Energy moments of the literal first kick on the unit count window. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c}

/-- The laboratory energy moment of the uncentered first kick grows at
most like the indicated power of (L) times a subpower factor. The
constant precedes the signed kick, basis, and annular labelled input. -/
theorem rareReturn_closing_incident_kick_power (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (m : ℕ)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
        (∀ q, ¬(δ ≤ ‖q‖ ∧ ‖q‖ ≤ M) → f q = 0) → normAmp f ≤ N →
        ∀ b : ℝ, L*b^2 ≤ 1 →
          let g := L • dilate L f
          x.F.energy.graphBound m (A.W S B ((b : ℂ) • g) S.vac) (G L * L^m) := by
  obtain ⟨C, hC, hDispl⟩ := rareReturn_reached_annular_displacement_joint_power S c.quantum m
  obtain ⟨G₀, hG₀, hPost⟩ :=
    rareReturn_closing_reached_postKick_joint_graph A S m hδ hM (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN)
  let W := (1+M)^m * (1+δ^(-3/4 : ℝ))
  let D₀ := 3+C*((c.hbar*M+1)*W*N)+(c.hbar*M+1)*N^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity [c.quantum.le, hC.le]
  refine ⟨fun L => G₀ L * D₀^m, ?_, ?_⟩
  · exact radialSubpower_mul hG₀ (radialSubpower_const _)
  filter_upwards [hPost, eventually_ge_atTop (1 : ℝ)] with L hPostL hL
  intro B f hf hfBand hfN b hb g
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hg : Amplitude g := line_valid (dilate_valid hL₀ hf) L
  have hgBand (q : Space3) (hq : ¬(δ/L ≤ ‖q‖ ∧ ‖q‖ ≤ M/L)) : g q = 0 := by
    have hz : f (L • q) = 0 := by
      apply hfBand
      rw [norm_smul, Real.norm_of_nonneg hL₀.le]
      intro hp
      exact hq ⟨(div_le_iff₀ hL₀).mpr (by simpa only [mul_comm] using hp.1),
        (le_div_iff₀ hL₀).mpr (by simpa only [mul_comm] using hp.2)⟩
    funext i
    simp [g, dilate, hz]
  have hgNorm : ‖shift g‖ ≤ L*(2*N) := by
    have h := shift_bound hg
    have hLabel : g = dilate L (L • f) := (dilate_smul_amp L (L : ℂ) f).symm
    rw [hLabel]
    rw [hLabel, relativeEntry_dilate_strength_norm hL₀ hf L, abs_of_nonneg hL₀.le] at h
    calc
      _ ≤ 2 * (L*normAmp f) := h
      _ ≤ 2 * (L*N) := by gcongr
      _ = _ := by ring
  let z := (L*b) • f
  have hz : Amplitude z := line_valid hf _
  have hzBand : ∀ᵐ q ∂volume, ¬(δ ≤ ‖q‖ ∧ ‖q‖ ≤ M) → z q = 0 :=
    ae_of_all _ fun q hq => by simp [z, hfBand q hq]
  have hzNorm : normAmp z = |L*b| * normAmp f := by
    change normAmp (((L*b : ℝ) : ℂ) • f) = _
    have hz' : Amplitude (((L*b : ℝ) : ℂ) • f) := hz
    rw [← ampLp_norm hz', ampLp_smul _ hf, norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm hf]
  have hAmp₀ : 0 ≤ normAmp f := by unfold normAmp; positivity
  have hAmpZ : 0 ≤ normAmp z := by unfold normAmp; positivity
  have hSquare : (normAmp z)^2 ≤ L*N^2 := by
    rw [hzNorm, mul_pow, sq_abs, mul_pow]
    have hProd : L^2*b^2 ≤ L := by nlinarith only [mul_le_mul_of_nonneg_left hb hL₀.le]
    exact mul_le_mul hProd (pow_le_pow_left₀ hAmp₀ hfN 2) (sq_nonneg _) hL₀.le
  have hLinear : normAmp z ≤ L*N := by
    apply (sq_le_sq₀ hAmpZ (mul_nonneg hL₀.le hN)).mp
    rw [mul_pow]
    exact hSquare.trans (mul_le_mul_of_nonneg_right
      (by simpa only [pow_two] using le_mul_of_one_le_left hL₀.le hL) (sq_nonneg N))
  let v := S.displacement z S.vac
  obtain ⟨y, hy, hyN⟩ := hDispl hδ hM hz hzBand (relativeEntry_vacuum_joint_graph S c.hbar m)
  have hY : ‖y‖ ≤ D₀^m * L^m := by
    rw [S.vac_norm, mul_one] at hyN
    refine hyN.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity [c.quantum.le, hC.le])
    change 3+C*((c.hbar*M+1)*W*normAmp z)+(c.hbar*M+1)*(normAmp z)^2 ≤ D₀*L
    have h₁ : 3 ≤ 3*L := le_mul_of_one_le_right (by norm_num) hL
    have h₂ := mul_le_mul_of_nonneg_left hLinear (show 0 ≤ C*((c.hbar*M+1)*W) by positivity [c.quantum.le, hC.le])
    have h₃ := mul_le_mul_of_nonneg_left hSquare (show 0 ≤ c.hbar*M+1 by positivity [c.quantum.le])
    dsimp only [D₀]
    nlinarith only [h₁, h₂, h₃]
  have hScale : S.scaling L v = S.displacement ((b : ℂ) • g) S.vac := by
    have hLabel : dilate L z = (b : ℂ) • g := by
      rw [show z = ((L*b : ℝ) : ℂ) • f from rfl, dilate_smul_amp, Complex.ofReal_mul,
        show g = (L : ℂ) • dilate L f from rfl, smul_smul, mul_comm]
    rw [show v = S.displacement z S.vac from rfl, S.scaling_displacement hL₀ hz, hLabel, S.scaling_vac hL₀]
  obtain ⟨w, hw, hwN⟩ := hPostL B hg (shift_support hg hgBand) hgNorm (-b) (by simpa using hb) hy
  have hWord : A.W S B (-(((-b : ℝ) : ℂ) • g)) (S.displacement (((-b : ℝ) : ℂ) • g) (S.scaling L v)) =
      A.W S B ((b : ℂ) • g) S.vac := by
    simp only [Complex.ofReal_neg, neg_smul, neg_neg, hScale]
    have hInv := S.displacement_inv (amplitude_neg (amplitude_smul (b : ℂ) hg)) S.vac
    rw [neg_neg] at hInv
    rw [hInv]
  rw [hWord] at hw
  let u := A.W S B ((b : ℂ) • g) S.vac
  have hGraph : Graph ((S.jointEnergy c.hbar 1).power m) ((x.F.scaling L).symm u) w := by
    rw [hF]
    exact hw
  obtain ⟨z', hz', hzN⟩ :=
    (rareReturn_reached_registration_joint_moments S hF hL₀ (Nat.cast_nonneg m)
      (le_refl (m : ℝ)) (le_refl (0 : ℝ)) (Nat.cast_nonneg m) (R := 0) hGraph).1
  rw [hF] at hz' ⊢
  obtain ⟨p, hp, hpN⟩ := sharpReturn_scaling_power c S hL₀ (Nat.cast_nonneg m) hz'
  rw [show (S.fock c.hbar).scaling L = S.scaling L from rfl,
    LinearIsometryEquiv.apply_symm_apply] at hp
  refine ⟨p, hp, hpN.trans ?_⟩
  have hGpos : 0 ≤ G₀ L := by
    have h₁ : 0 < ‖y‖ := by
      have he : ‖v‖ ≤ ‖y‖ := by
        obtain ⟨q, hq, hqN⟩ := powerMono (S.joint_nonnegative c.quantum zero_le_one) (Nat.cast_nonneg m) hy
        have hvq : v = q := (powerZero _ _ _).mp hq
        rw [hvq]
        exact hqN
      exact (by simpa only [v, LinearIsometryEquiv.norm_map, S.vac_norm] using he : 1 ≤ ‖y‖).trans_lt' zero_lt_one
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hwN) h₁
  have hInv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  rw [max_eq_left hInv, Real.one_rpow, one_mul]
  exact ((hzN.trans hwN).trans (mul_le_mul_of_nonneg_left hY hGpos)).trans_eq (by ring)

end QG.Scalar.Fields
