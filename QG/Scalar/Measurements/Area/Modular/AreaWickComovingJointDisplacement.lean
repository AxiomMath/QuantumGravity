import QG.Scalar.Measurements.Area.Modular.AreaWickComovingHalfGraph
import QG.Scalar.Measurements.Area.Modular.AreaWickComovingJointGraph
import QG.Scalar.Fields.Operators.Frequency
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberDrift

/-! Ordinary displacement in the full joint number and momentum graph. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

variable {H : Hilbert}

/-- The original ordinary displacement acts on the joint half-order graph.
The endpoint estimate is at order one on the same sectors. -/
theorem areaWick_displacement_jointHalfGraph (S : Sectors H) {h : ℝ} (hh : 0 < h) :
    ∃ D > (0 : ℝ), ∀ {f : Amp},
      let ω (k : Space3) := h * ‖k‖ + 1
      let g := Complex.I • weightAmp ω f
      Amplitude f →
      Amplitude (weightAmp (labelWeight 1) f) →
      Amplitude (weightAmp ω f) →
      Amplitude (weightAmp ω (weightAmp (labelWeight 1) f)) →
      ∀ M ≥ (0 : ℝ), Amplitude (weightAmp (labelWeight 1) g) →
        normAmp (weightAmp (labelWeight 1) g) ≤ M →
        ∀ {v y : H.E}, Graph ((S.jointEnergy h 1).power (1/2)) v y →
          (S.jointEnergy h 1).graphBound (1/2) (S.displacement f v)
            ((3 + D * M + |(pairAmp f (weightAmp ω f)).re|) * ‖y‖) := by
  obtain ⟨D, hD, hOne⟩ := rareReturn_reached_displacement_joint_power S hh 1
  refine ⟨D, hD, ?_⟩
  intro f ω g hf hf₁ hω hω₁ M hM hg hgM v y hy
  let C := 3 + D * M + |(pairAmp f (weightAmp ω f)).re|
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith [mul_nonneg hD.le hM, abs_nonneg (pairAmp f (weightAmp ω f)).re]
  have hLabel (j : ℕ) (hj : j < 1) :
      Amplitude (weightAmp (labelWeight (j+1)) g) ∧
      normAmp (weightAmp (labelWeight (j+1)) g) ≤ M := by
    have hj₀ : j = 0 := by omega
    subst j
    exact ⟨hg, hgM⟩
  apply areaWick_unitary_halfGraph_of_one (S.joint_nonnegative hh zero_le_one)
    (S.displacement f) hC _ hy
  intro u z hz
  simpa only [Nat.cast_one, pow_one, C] using
    hOne hf hf₁ hω hω₁ M hM hLabel (by simpa only [Nat.cast_one] using hz)

private theorem areaWick_plainWeight_le_labelWeight {f : Amp} (hf : Amplitude f) (m : ℕ)
    (hW : Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp (fun k => (‖k‖ + 1)^m) f) ∧
      normAmp (weightAmp (fun k => (‖k‖ + 1)^m) f) ≤ normAmp (weightAmp (labelWeight m) f) := by
  let w (k : Space3) := (‖k‖ + 1)^m
  have hw : Measurable w := by fun_prop
  have hDom (k : Space3) (i : Component) :
      ‖weightAmp w f k i‖ ≤ ‖weightAmp (labelWeight m) f k i‖ := by
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (by dsimp [w]; positivity),
      Real.norm_of_nonneg (by unfold labelWeight; positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [w, labelWeight, add_comm ‖k‖ 1]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have h : Amplitude (weightAmp w f) := by
    refine ⟨fun i => (hW.1 i).mono ?_ (ae_of_all _ fun k => hDom k i), ?_⟩
    · exact hw.complex_ofReal.aestronglyMeasurable.smul (hf.1 i).aestronglyMeasurable
    · filter_upwards [hf.2] with k hk using screen_smul (w k : ℂ) hk
  exact ⟨h, normAmp_le_of_component_le h hW hDom⟩

/-- One weighted family on the original label supplies both joint graphs
needed by the half-displacement comparison. The norm price uses orders
through three, and the vacuum input stays on the original sectors. -/
theorem areaWick_halfDisplacement_jointGraphs (S : Sectors H) :
    ∃ C > (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      ∀ M ≥ (0 : ℝ),
      (∀ m : ℕ, Amplitude (weightAmp (labelWeight m) f) ∧
        (m ≤ 3 → normAmp (weightAmp (labelWeight m) f) ≤ M)) →
      let E := S.jointEnergy 1 1
      let g := (1/2 : ℂ) • f
      let R := 3 + C * (M/2) + (M/2)^2
      1 ≤ R ∧
      (∀ v y : H.E, Graph (E.power (1/2)) v y →
        E.graphBound (1/2) (S.displacement g v) (R * ‖y‖)) ∧
      E.graphBound 2 (S.displacement g S.vac) (R^2) := by
  obtain ⟨C₁, hC₁, hHalf⟩ := areaWick_displacement_jointHalfGraph S zero_lt_one
  obtain ⟨C₂, hC₂, hTwo⟩ := rareReturn_reached_displacement_joint_power S zero_lt_one 2
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro f hf M hM hW E g R
  let ω (k : Space3) := ‖k‖ + 1
  have hg : Amplitude g := amplitude_smul _ hf
  have hHalfW (m : ℕ) : weightAmp (labelWeight m) g =
      (1/2 : ℂ) • weightAmp (labelWeight m) f := by
    funext k i
    simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  have hWeighted (m : ℕ) : Amplitude (weightAmp (labelWeight m) g) ∧
      (m ≤ 3 → normAmp (weightAmp (labelWeight m) g) ≤ M/2) := by
    rw [hHalfW]
    have h := (hW m).1
    refine ⟨amplitude_smul _ h, fun hm => ?_⟩
    rw [← ampLp_norm (amplitude_smul _ h), ampLp_smul _ h, norm_smul, ampLp_norm h]
    have hHalfNorm : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by
      norm_num [norm_div]
    rw [hHalfNorm]
    linarith [(hW m).2 hm]
  have hgNorm : normAmp g ≤ M/2 := by
    have h := (areaWick_plainWeight_le_labelWeight hg 0 (hWeighted 0).1).2
    have hEq : weightAmp (fun k : Space3 => (‖k‖ + 1)^0) g = g := by
      funext k i
      simp [weightAmp]
    exact (hEq ▸ h).trans ((hWeighted 0).2 (by omega))
  obtain ⟨hω, hωNorm⟩ := areaWick_plainWeight_le_labelWeight hg 1 (hWeighted 1).1
  have hω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    have hEq : weightAmp ω (weightAmp (labelWeight 1) g) = weightAmp (labelWeight 2) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, labelWeight, ω, pow_one, add_comm ‖k‖ 1,
        Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    exact hEq.symm ▸ (hWeighted 2).1
  have hLabel (j : ℕ) (hj : j < 2) :
      Amplitude (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)) ∧
      normAmp (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)) ≤ M/2 := by
    have hEq : weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp (labelWeight (j+2)) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, labelWeight, ω, add_comm ‖k‖ 1,
        show j + 2 = (j+1) + 1 by omega, pow_succ' _ (j+1), Complex.ofReal_mul]
      ring
    rw [hEq]
    have h := (hWeighted (j+2)).1
    refine ⟨amplitude_smul _ h, ?_⟩
    simpa only [← ampLp_norm (amplitude_smul Complex.I h), ampLp_smul _ h,
      norm_smul, Complex.norm_I, one_mul, ampLp_norm h] using (hWeighted (j+2)).2 (by omega)
  have hM₂ : 0 ≤ M/2 := by positivity
  have hMean : |(pairAmp g (weightAmp ω g)).re| ≤ (M/2)^2 := by
    apply (Complex.abs_re_le_norm _).trans ((pair_bound hg (by simpa only [ω, pow_one] using hω)).trans ?_)
    rw [pow_two]
    have hωN : normAmp (weightAmp ω g) ≤ M/2 := by
      simpa only [ω, pow_one] using hωNorm.trans ((hWeighted 1).2 (by omega))
    exact mul_le_mul hgNorm hωN (Real.sqrt_nonneg _) hM₂
  have hC₀ : 0 ≤ C := hC₁.le.trans (le_max_left _ _)
  have hR : 1 ≤ R := by
    dsimp only [R]
    linarith [mul_nonneg hC₀ hM₂, sq_nonneg (M/2)]
  have hCompare {D : ℝ} (hD : D ≤ C) :
      3 + D * (M/2) + |(pairAmp g (weightAmp ω g)).re| ≤ R :=
    add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hD hM₂) _) hMean
  refine ⟨hR, ?_, ?_⟩
  · intro v y hy
    obtain ⟨z, hz, hzN⟩ := hHalf hg (hWeighted 1).1
      (by simpa only [one_mul, pow_one] using hω) (by simpa only [one_mul] using hω₁)
      (M/2) hM₂ (by simpa only [one_mul] using (hLabel 0 (by omega)).1)
      (by simpa only [one_mul] using (hLabel 0 (by omega)).2) hy
    refine ⟨z, hz, hzN.trans ?_⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hCompare (le_max_left _ _)) (norm_nonneg y)
  · obtain ⟨z, hz, hzN⟩ := hTwo hg (hWeighted 1).1
      (by simpa only [one_mul, pow_one] using hω) (by simpa only [one_mul] using hω₁)
      (M/2) hM₂ (fun j hj => by simpa only [one_mul] using hLabel j hj)
      (by simpa only [Nat.cast_ofNat] using areaWick_jointVacuum S 1 1 2)
    refine ⟨z, ?_, ?_⟩
    · simpa only [Nat.cast_ofNat] using hz
    · simp only [one_mul, S.vac_norm, mul_one] at hzN
      exact hzN.trans (pow_le_pow_left₀ (by positivity) (hCompare (le_max_right _ _)) 2)

end QG.Scalar.Laboratory
