import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol

/-! The frozen grazing action in the unweighted, physical and energy norms. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open scoped ComplexConjugate

set_option autoImplicit false

private theorem add_mate_bound {y : Amp} (hy : Amplitude y) (a b : ℂ) {M : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    Amplitude (a • y + b • realMate y) ∧
      normAmp (a • y + b • realMate y) ≤ (2 * M) * normAmp y := by
  have hm := mate_valid hy
  have hmate : normAmp (realMate y) = normAmp y := by
    simp only [normAmp, mate_pair, Complex.conj_re]
  have hsum := amplitude_add (amplitude_smul a hy) (amplitude_smul b hm)
  refine ⟨hsum, ?_⟩
  rw [← ampLp_norm hsum, ampLp_add (amplitude_smul a hy) (amplitude_smul b hm)]
  calc
    ‖ampLp (a • y) + ampLp (b • realMate y)‖ ≤
        ‖ampLp (a • y)‖ + ‖ampLp (b • realMate y)‖ := norm_add_le _ _
    _ = (‖a‖ + ‖b‖) * normAmp y := by
      rw [ampLp_smul a hy, ampLp_smul b hm, norm_smul, norm_smul,
        ampLp_norm hy, ampLp_norm hm, hmate, ← add_mul]
    _ ≤ (2 * M) * normAmp y := by
      rw [two_mul M]
      exact mul_le_mul_of_nonneg_right (add_le_add ha hb) (Real.sqrt_nonneg _)

private theorem weightedAmp_add_mate (w : Space3 → ℝ) (hw : ∀ k, w (-k) = w k)
    (a b : ℂ) (y : Amp) :
    weightedAmp (a • y + b • realMate y) w =
      a • weightedAmp y w + b • realMate (weightedAmp y w) := by
  have hm : realMate (weightedAmp y w) = weightedAmp (realMate y) w := by
    funext k i
    simp [realMate, weightedAmp, hw, Complex.real_smul]
  rw [hm]
  funext k i
  simp only [weightedAmp, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem packet_bound {lam M : ℝ} (hl : Real.sqrt lam ≤ M) (hi : (Real.sqrt lam)⁻¹ ≤ M)
    {y : Amp} (hy : Amplitude y) :
    Amplitude (ordinaryPacket lam y) ∧ normAmp (ordinaryPacket lam y) ≤ 2*M*normAmp y := by
  apply add_mate_bound hy (↑((Real.sqrt lam + (Real.sqrt lam)⁻¹) / 2 : ℝ))
    (↑((Real.sqrt lam - (Real.sqrt lam)⁻¹) / 2 : ℝ))
  all_goals
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.sqrt_nonneg lam, inv_nonneg.mpr (Real.sqrt_nonneg lam)]

private theorem frozen_bound {d v M : ℝ} (hd : |d| ≤ M) (hv : |v| ≤ M)
    {y : Amp} (hy : Amplitude y) :
    Amplitude (frozenRate d v y) ∧ normAmp (frozenRate d v y) ≤ 2*M*normAmp y :=
  add_mate_bound hy (-(d : ℂ) * Complex.I) ((v : ℂ) * Complex.I)
    (by simpa only [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] using hd)
    (by simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] using hv)

private theorem weighted_frozen (lam d v : ℝ) (f : Amp)
    (w : Space3 → ℝ) (hw : ∀ k, w (-k) = w k) :
    weightedAmp (ordinaryPacket lam (frozenRate d v f)) w =
      ordinaryPacket lam (frozenRate d v (weightedAmp f w)) := by
  have hp (y : Amp) : weightedAmp (ordinaryPacket lam y) w =
      ordinaryPacket lam (weightedAmp y w) :=
    weightedAmp_add_mate w hw (↑((Real.sqrt lam + (Real.sqrt lam)⁻¹) / 2 : ℝ))
      (↑((Real.sqrt lam - (Real.sqrt lam)⁻¹) / 2 : ℝ)) y
  have hr : weightedAmp (frozenRate d v f) w = frozenRate d v (weightedAmp f w) :=
    weightedAmp_add_mate w hw (-(d : ℂ) * Complex.I) ((v : ℂ) * Complex.I) f
  rw [hp,hr]

/-- The ordinary packet and frozen rate preserve the two weighted amplitude
domains with the same norm bounds as in momentum Lebesgue measure. -/
theorem flight_grazing_weight (c : Constants) {f : Amp} (hf : Amplitude f)
    (hf₀ : Amplitude (toAmp c f)) (hf₁ : Amplitude (toEnergy c f))
    {lam d v M : ℝ} (hl : Real.sqrt lam ≤ M) (hi : (Real.sqrt lam)⁻¹ ≤ M)
    (hd : |d| ≤ M) (hv : |v| ≤ M) :
    let p := ordinaryPacket lam f
    let g := ordinaryPacket lam (frozenRate d v f)
    Amplitude p ∧ normAmp p ≤ (2*M) * normAmp f ∧
    Amplitude g ∧ normAmp g ≤ (2*M)^2 * normAmp f ∧
    Amplitude (toAmp c g) ∧ normAmp (toAmp c g) ≤ (2*M)^2 * normAmp (toAmp c f) ∧
    Amplitude (toEnergy c g) ∧ normAmp (toEnergy c g) ≤ (2*M)^2 * normAmp (toEnergy c f) := by
  dsimp only
  have hM : 0 ≤ 2 * M := mul_nonneg (by norm_num) ((Real.sqrt_nonneg lam).trans hl)
  have hcomp {y : Amp} (hy : Amplitude y) :
      Amplitude (ordinaryPacket lam (frozenRate d v y)) ∧
        normAmp (ordinaryPacket lam (frozenRate d v y)) ≤ (2 * M)^2 * normAmp y := by
    obtain ⟨hr, hnr⟩ := frozen_bound hd hv hy
    obtain ⟨hp, hnp⟩ := packet_bound hl hi hr
    exact ⟨hp, hnp.trans (by
      simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left hnr hM)⟩
  have hweight := weighted_frozen lam d v f
  have h₀ : toAmp c (ordinaryPacket lam (frozenRate d v f)) =
      ordinaryPacket lam (frozenRate d v (toAmp c f)) :=
    hweight _ (fun k => by rw [norm_neg])
  have h₁ : toEnergy c (ordinaryPacket lam (frozenRate d v f)) =
      ordinaryPacket lam (frozenRate d v (toEnergy c f)) :=
    hweight _ (fun k => by rw [norm_neg])
  rw [h₀, h₁]
  obtain ⟨hp, hnp⟩ := packet_bound hl hi hf
  obtain ⟨hg, hng⟩ := hcomp hf
  obtain ⟨hg₀, hng₀⟩ := hcomp hf₀
  obtain ⟨hg₁, hng₁⟩ := hcomp hf₁
  exact ⟨hp, hnp, hg, hng, hg₀, hng₀, hg₁, hng₁⟩

end QG.Scalar.Fields
