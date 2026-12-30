import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedCone
import QG.Boson.AmpSpace
import QG.ScalarModel.Amplitudes
import QG.Recognition.Square

/-! The angular density and classical measured profiles of the two ordered copies. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Polynomial ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

private def angularDensityEnergy (ρ : Space3 → ℝ) : ℝ := ∫ k, ρ k
private def angularDensityFlux (ρ : Space3 → ℝ) : Space3 := ∫ k, (ρ k / ‖k‖) • k

private theorem angularDensityIntegrand_norm (ρ : Space3 → ℝ) (k : Space3) :
    ‖(ρ k / ‖k‖) • k‖ ≤ ‖ρ k‖ := by
  by_cases hk : k = 0
  · simp [hk]
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg k),
    div_mul_cancel₀ _ (norm_pos_iff.mpr hk).ne', Real.norm_eq_abs]

private theorem angularDensityIntegrand_integrable {ρ : Space3 → ℝ} (hρ : Integrable ρ) :
    Integrable (fun k : Space3 => (ρ k / ‖k‖) • k) volume := by
  have hInv : Measurable (fun k : Space3 => ‖k‖⁻¹) := measurable_norm.inv
  apply hρ.norm.mono' ?_ (.of_forall (angularDensityIntegrand_norm ρ))
  simp only [div_eq_mul_inv]
  exact (hρ.aestronglyMeasurable.mul hInv.aestronglyMeasurable).smul
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (id : Space3 → Space3) volume)

private theorem angularDensityFlux_le {ρ : Space3 → ℝ} (hρ : Integrable ρ) (hpos : ∀ k, 0 ≤ ρ k) :
    ‖angularDensityFlux ρ‖ ≤ angularDensityEnergy ρ := by
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (angularDensityIntegrand_integrable hρ).norm hρ fun k => ?_)
  simpa only [Real.norm_of_nonneg (hpos k)] using angularDensityIntegrand_norm ρ k

/-- Integrating the actual energy density `sq y` gives the classical energy. -/
theorem trialOrderedDensityEnergy_eq {y : Amp} (hy : Amplitude y) :
    angularDensityEnergy (sq y) = normAmp y ^ 2 := by
  have hi (i : Component) : Integrable (fun k => conj (y k i) * y k i) volume :=
    (hy.1 i).star.integrable_mul (hy.1 i)
  rw [← Complex.ofReal_re (normAmp y ^ 2), Complex.ofReal_pow, ← Boson.pair_norm_sq hy, pairAmp]
  change _ = RCLike.re (∫ k, ∑ a, conj (y k a) * y k a)
  rw [← integral_re (integrable_finsetSum _ (fun i _ => hi i))]
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  change (∑ a, ‖y k a‖ ^ 2) = (∑ i, conj (y k i) * y k i).re
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- Measured energy at the selected lower edge. -/
def trialOrderedMeasuredV (y : Amp) (Θ : Space3 → ℝ) : ℝ :=
  angularDensityEnergy fun k => Θ k ^ 2 * sq y k

/-- The measured spatial charge uses the same edge and the same multiplier. -/
def trialOrderedMeasuredB (y : Amp) (Θ : Space3 → ℝ) : Space3 :=
  angularDensityFlux fun k => Θ k ^ 2 * sq y k

def trialOrderedMeasuredDefect (y : Amp) (Θ : Space3 → ℝ) : ℝ :=
  trialOrderedMeasuredV y Θ ^ 2 - ‖trialOrderedMeasuredB y Θ‖ ^ 2

def trialOrderedPhysicalDefect (y : Amp) : ℝ := normAmp y ^ 2 - ‖flux y‖

private theorem angularDensity_cut_split {ρ Θ : Space3 → ℝ} (hρ : Integrable ρ)
    (hpos : ∀ k, 0 ≤ ρ k) (hΘ : Measurable Θ) (hΘrange : ∀ k, Θ k ∈ Icc (0 : ℝ) 1) :
    let cut := fun k => Θ k ^ 2 * ρ k
    let rest := fun k => (1 - Θ k ^ 2) * ρ k
    Integrable cut ∧ Integrable rest ∧
    angularDensityEnergy ρ = angularDensityEnergy cut + angularDensityEnergy rest ∧
    angularDensityFlux ρ = angularDensityFlux cut + angularDensityFlux rest := by
  let cut := fun k => Θ k ^ 2 * ρ k
  let rest := fun k => (1 - Θ k ^ 2) * ρ k
  have hθ (k : Space3) : Θ k ^ 2 ≤ 1 := by
    have hu := hΘrange k
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have hcut : Integrable cut := hρ.mono' ((hΘ.pow_const 2).aestronglyMeasurable.mul
    hρ.aestronglyMeasurable) <| .of_forall fun k => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos k))]
      exact mul_le_of_le_one_left (hpos k) (hθ k)
  have hrest : Integrable rest := hρ.mono' ((measurable_const.sub (hΘ.pow_const 2)).aestronglyMeasurable.mul
    hρ.aestronglyMeasurable) <| .of_forall fun k => by
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hθ k)) (hpos k))]
      exact mul_le_of_le_one_left (hpos k) (sub_le_self _ (sq_nonneg _))
  have he (k : Space3) : ρ k = cut k + rest k := by dsimp [cut, rest]; ring
  refine ⟨hcut, hrest, ?_, ?_⟩
  · unfold angularDensityEnergy
    rw [← integral_add hcut hrest]
    exact integral_congr_ae (.of_forall he)
  · unfold angularDensityFlux
    rw [← integral_add (angularDensityIntegrand_integrable hcut)
      (angularDensityIntegrand_integrable hrest)]
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    change (ρ k / ‖k‖) • k = (cut k / ‖k‖) • k + (rest k / ‖k‖) • k
    rw [he k, add_div, add_smul]

/-- The measured cone defect is controlled by the full defect, even at
zero momentum. The complementary angular density pays for the difference. -/
theorem trialOrderedMeasured_bounds {y : Amp} (hy : Amplitude y) {Θ : Space3 → ℝ}
    (hΘ : Measurable Θ) (hΘrange : ∀ k, Θ k ∈ Icc (0 : ℝ) 1) :
    let v := normAmp y ^ 2
    let d := trialOrderedPhysicalDefect y
    let V := trialOrderedMeasuredV y Θ
    let M := ‖trialOrderedMeasuredB y Θ‖
    V ∈ Icc 0 v ∧ d ∈ Icc 0 v ∧ M ≤ V ∧ V - M ≤ d ∧
    trialOrderedMeasuredDefect y Θ ≤ 2 * v * d := by
  let ρ := ScalarModel.sq y
  let cut := fun k => Θ k ^ 2 * ρ k
  let rest := fun k => (1 - Θ k ^ 2) * ρ k
  have hρ : Integrable ρ := integrable_finsetSum _ fun i _ => Recognition.sqInt (hy.1 i)
  have hp (k : Space3) : 0 ≤ ρ k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpCut (k : Space3) : 0 ≤ cut k := mul_nonneg (sq_nonneg _) (hp k)
  have hpRest (k : Space3) : 0 ≤ rest k :=
    mul_nonneg (sub_nonneg.mpr (by
      have hθ := hΘrange k
      nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)])) (hp k)
  obtain ⟨hcut, hrest, hE, hFlux⟩ := angularDensity_cut_split hρ hp hΘ hΘrange
  let v := normAmp y ^ 2
  let d := trialOrderedPhysicalDefect y
  let V := trialOrderedMeasuredV y Θ
  let M := ‖trialOrderedMeasuredB y Θ‖
  change V ∈ Icc 0 v ∧ d ∈ Icc 0 v ∧ M ≤ V ∧ V - M ≤ d ∧
    trialOrderedMeasuredDefect y Θ ≤ 2 * v * d
  have hV₀ : 0 ≤ V := integral_nonneg hpCut
  have hvR : v = V + angularDensityEnergy rest := (trialOrderedDensityEnergy_eq hy).symm.trans hE
  have hVv : V ≤ v := by rw [hvR]; exact le_add_of_nonneg_right (integral_nonneg hpRest)
  have hM : M ≤ V := angularDensityFlux_le hcut hpCut
  have hd₀ : 0 ≤ d := sub_nonneg.mpr ((angularDensityFlux_le hρ hp).trans_eq
    (trialOrderedDensityEnergy_eq hy))
  have hB : ‖flux y‖ ≤ M + angularDensityEnergy rest := by
    change ‖angularDensityFlux ρ‖ ≤ _
    rw [hFlux]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) (angularDensityFlux_le hrest hpRest))
  have hd : V - M ≤ d := by
    change V - M ≤ v - ‖flux y‖
    linarith
  refine ⟨⟨hV₀, hVv⟩, ⟨hd₀, sub_le_self _ (norm_nonneg _)⟩, hM, hd, ?_⟩
  change V ^ 2 - M ^ 2 ≤ _
  rw [sq_sub_sq]
  exact mul_le_mul (by linarith) hd (sub_nonneg.mpr hM) (by positivity [hV₀])

/-- Free measurements and compressed polynomial values are taken from
each copy at its own lower edge. -/
structure TrialOrderedClassicalCopy where
  taper : Space3 → ℝ
  mass : ℝ
  extraEnergy : ℝ
  reserveEnergy : ℝ
  reserveProfile : ℝ

def trialOrderedSine (a : ℝ) (φ : ℝ → ℝ) (D : ℝ) : ℝ :=
  Real.sin (φ (D / a ^ 2))

def trialOrderedStep (a h : ℝ) (χ : ℝ → ℝ) (D : ℝ) : ℝ :=
  χ (h * D / a ^ 2 - 1)

def trialOrderedMeasuredSlack (a h : ℝ) (clip : ℝ → ℝ) (y : Amp)
    (q : TrialOrderedClassicalCopy) : ℝ :=
  let V := trialOrderedMeasuredV y q.taper
  trialOrderedSlack a h q.mass (clip V * V) ‖clip V • trialOrderedMeasuredB y q.taper‖

def trialOrderedMeasuredGate (a h : ℝ) (φ χ clip : ℝ → ℝ) (H : ℝ[X])
    (y : Amp) (q : TrialOrderedClassicalCopy) : ℝ :=
  let D := trialOrderedMeasuredDefect y q.taper
  trialOrderedGate (trialOrderedSine a φ D) (Real.cos (φ (D / a ^ 2)))
    (trialOrderedStep a h χ D) (H.eval (trialOrderedMeasuredSlack a h clip y q))

def trialOrderedMeasuredCopy (a h bias γ β : ℝ) (φ χ clip : ℝ → ℝ) (H : ℝ[X])
    (y : Amp) (q : TrialOrderedClassicalCopy) : ℝ :=
  trialOrderedCopy γ q.mass (trialOrderedMeasuredGate a h φ χ clip H y q)
    (trialOrderedCorrection bias β q.mass q.extraEnergy q.reserveEnergy q.reserveProfile)

def trialOrderedMeasuredTwo (a h bias γ β : ℝ) (φ χ clip : ℝ → ℝ) (H : ℝ[X])
    (y : Amp) (q : Fin 2 → TrialOrderedClassicalCopy) : ℝ :=
  trialOrderedTwo (trialOrderedSine a φ (trialOrderedMeasuredDefect y (q 0).taper))
    (trialOrderedMeasuredCopy a h bias γ β φ χ clip H y (q 0))
    (trialOrderedMeasuredCopy a h bias γ β φ χ clip H y (q 1))

/-- The compressed energy estimates supply the normalized correction
cap. This uses the same correction on both sides of each gate. -/
theorem trialOrderedCorrection_cap {a b bias β P E Eν A pCap : ℝ}
    (hBias : 0 ≤ bias) (hβ : 0 ≤ β)
    (hP : |P| ≤ pCap * a ^ 3) (hE : |E| ≤ (4 * a) ^ 3)
    (hEν : |Eν| ≤ (4 * a) ^ 3 / b) (hA : |A| ≤ 1) :
    |trialOrderedCorrection bias β P E Eν A| ≤ (bias * pCap + 64 * β + 64 / b) * a ^ 3 := by
  unfold trialOrderedCorrection
  calc
    _ ≤ |bias * P| + |β * E| + |A * Eν * A| := by
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ bias * (pCap * a ^ 3) + β * ((4 * a) ^ 3) + (4 * a) ^ 3 / b := by
      simp only [abs_mul, abs_of_nonneg hBias, abs_of_nonneg hβ]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP hBias)
        (mul_le_mul_of_nonneg_left hE hβ)) <|
        ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA).trans
          ((mul_le_of_le_one_left (abs_nonneg _) hA).trans hEν))
    _ = _ := by ring

/-- The classical lower bound for the complete measured two-copy middle
on the original shell. The compressed mass and energy estimates, and the
finite polynomial's range and approximation at the two slack values,
are explicit inputs. -/
theorem trialOrderedMeasuredTwo_cone {y : Amp} (hy : Amplitude y)
    {a h bias γ β ε pCap rCap : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hv : normAmp y ^ 2 ∈ Icc (a / 2) (2 * a)) (hγ : γ ∈ Icc (0 : ℝ) 1)
    (φ χ clip : ℝ → ℝ) (H : ℝ[X]) (q : Fin 2 → TrialOrderedClassicalCopy)
    (hΘ : ∀ i, Measurable (q i).taper)
    (hΘrange : ∀ i k, (q i).taper k ∈ Icc (0 : ℝ) 1)
    (hφzero : ∀ x ≤ 1 / 16, φ x = 0)
    (hχzero : ∀ x ≤ 0, χ x = 0) (hχrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hClip : ∀ x ≤ 4 * a, clip x = 1)
    (hH : ∀ i, H.eval (trialOrderedMeasuredSlack a h clip y (q i)) ∈ Icc (0 : ℝ) 1)
    (hApprox : ∀ i, let L := trialOrderedMeasuredSlack a h clip y (q i)
      |H.eval L - χ (h * L / a ^ 3 - 1)| ≤ ε)
    (hP : -((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤ (q 0).mass)
    (hCap : ∀ i, |(q i).mass| ≤ pCap * a ^ 3)
    (hR : ∀ i, |trialOrderedCorrection bias β (q i).mass (q i).extraEnergy
      (q i).reserveEnergy (q i).reserveProfile| ≤ rCap * a ^ 3)
    (hExterior : pCap + rCap ≤ 7 / 18432)
    (hFar : γ * pCap + rCap + 4 * γ ≤ 1 / h)
    (hNear : 2 * γ * ε * pCap + ε ^ 2 * rCap ≤ γ / (8 * h)) :
    -(1 - γ / 2) * ((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤
      trialOrderedMeasuredTwo a h bias γ β φ χ clip H y q := by
  let v := normAmp y ^ 2
  let d := trialOrderedPhysicalDefect y
  let D (i : Fin 2) := trialOrderedMeasuredDefect y (q i).taper
  let J (i : Fin 2) := trialOrderedSine a φ (D i)
  let K (i : Fin 2) := Real.cos (φ (D i / a ^ 2))
  let U (i : Fin 2) := trialOrderedStep a h χ (D i)
  let L (i : Fin 2) := trialOrderedMeasuredSlack a h clip y (q i)
  let W (i : Fin 2) := trialOrderedMeasuredGate a h φ χ clip H y (q i)
  have hb (i : Fin 2) := trialOrderedMeasured_bounds hy (hΘ i) (hΘrange i)
  have hTrig (i : Fin 2) : J i ^ 2 + K i ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hU (i : Fin 2) : U i ∈ Icc (0 : ℝ) 1 := hχrange _
  have hW (i : Fin 2) : W i ∈ Icc (0 : ℝ) 1 :=
    trialOrderedGate_mem_Icc (hTrig i) (hU i) (hH i)
  have hJd : J 0 ≠ 0 → a ^ 2 / 16 ≤ D 0 := by
    intro hn
    by_contra! hD
    apply hn
    have ht : D 0 / a ^ 2 ≤ 1 / 16 :=
      (div_le_iff₀ (pow_pos ha 2)).mpr (by linarith)
    simp [J, trialOrderedSine, hφzero _ ht]
  have hUd : U 0 ≠ 0 → a ^ 2 / h ≤ D 0 := by
    intro hn
    by_contra! hD
    apply hn
    have hs : h * D 0 ≤ a ^ 2 := by
      have he := (lt_div_iff₀ hh).mp hD
      linarith
    have ht : h * D 0 / a ^ 2 - 1 ≤ 0 := sub_nonpos.mpr
      ((div_le_iff₀ (pow_pos ha 2)).mpr (by simpa only [one_mul] using hs))
    exact hχzero _ ht
  have hL : L 0 ≤ (q 0).mass + v ^ 2 * d := by
    let V := trialOrderedMeasuredV y (q 0).taper
    have ht : clip V = 1 := hClip V (by linarith [(hb 0).1.2, hv.2])
    change trialOrderedSlack a h (q 0).mass (clip V * V)
      ‖clip V • trialOrderedMeasuredB y (q 0).taper‖ ≤ _
    rw [ht, one_mul, one_smul]
    exact trialOrderedSlack_le (hb 0).1 (norm_nonneg _) (hb 0).2.1.1 (hb 0).2.2.2.1
  have hSmall : J 0 = 0 → L 0 < a ^ 3 / h → W 0 ≤ ε := by
    intro hJ hl
    have hs : h * L 0 ≤ a ^ 3 := by
      have he := (lt_div_iff₀ hh).mp hl
      linarith
    have ht : h * L 0 / a ^ 3 - 1 ≤ 0 := sub_nonpos.mpr
      ((div_le_iff₀ (pow_pos ha 3)).mpr (by simpa only [one_mul] using hs))
    have hHnear : H.eval (L 0) ≤ ε := by
      have he := hApprox 0
      change |H.eval (L 0) - χ (h * L 0 / a ^ 3 - 1)| ≤ ε at he
      rw [hχzero _ ht, sub_zero, abs_le] at he
      exact he.2
    exact trialOrderedGate_small hJ (hTrig 0) (hU 0) ⟨(hH 0).1, hHnear⟩
  have hZero : J 0 = 0 → U 0 = 0 → W 0 = 0 := by
    intro hs hu
    change trialOrderedGate (J 0) (K 0) (U 0) (H.eval (L 0)) = 0
    simp [trialOrderedGate, hs, hu]
  unfold trialOrderedMeasuredTwo trialOrderedMeasuredCopy
  exact trialOrderedTwo_cone ha hv (hb 0).2.1 hh hγ
    (by linarith [hTrig 0, sq_nonneg (K 0)]) (hb 0).2.2.2.2 hJd hUd (hW 0) (hW 1)
    hZero hSmall hP hL (hCap 0) (hCap 1)
    (hR 0) (hR 1) hExterior hFar hNear

end QG.Scalar.Scattering
