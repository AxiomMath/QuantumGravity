import QG.Scalar.Measurements.Survey.Estimation.PilotIdealKernel

/-! Uniform chord moments for every positive register size. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotTree (histories)
open QG.Scalar.Laboratory.PilotChordInverse (divisor)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

private theorem pilot_ideal_even_all (f : ℝ → ℝ) (hf : ∀ j : ℕ, ContDiff ℝ j f)
    (hs : tsupport f ⊆ Set.Ioo 0 1) (hne : ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t ≠ 0) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ) (a : Arm w L), a.sample = f →
      ∀ (V : Sectors x.H) {d : Amp}, Amplitude d →
      ∀ {A : Spectrum x.H}, Stone A (fun t => V.displacement (t • d)) →
      ∀ Φ : ℝ,
        (∑ m : Fin a.P, ‖pilotCyclicOutcome m - cis (-Φ)‖ ^ (2 * j) *
          ‖pilotArmColumns a (pilotIdealArmColumn a V Φ d) m‖ ^ 2) ≤
          B * ((a.P : ℝ)⁻¹ + normAmp d / Real.sqrt a.P) ^ (2 * j) := by
  obtain ⟨ε, hε, hε₁, hleft, hright⟩ := pilot_sample_margin hs
  obtain ⟨B₀, _, P₁, hNorm⟩ := pilot_sample_normalization (hf 0).continuous hne
  obtain ⟨M, _, hProf⟩ := pilot_displaced_profile (H := x.H) f hf hε hε₁ hleft hright j
  obtain ⟨P₂, hP₂⟩ := exists_nat_gt ((j : ℝ) / ε)
  let cutoff := max P₁ P₂
  let B := max ((B₀ * M)^2) ((2 * (cutoff : ℝ)) ^ (2 * j))
  refine ⟨B, (sq_nonneg _).trans (le_max_left _ _), ?_⟩
  intro L a ha V d hd A hStone Φ
  have hP : (0 : ℝ) < a.P := by exact_mod_cast a.levels_positive
  let t := (a.P : ℝ)⁻¹ + normAmp d / Real.sqrt a.P
  have hd₀ : 0 ≤ normAmp d := Real.sqrt_nonneg _
  have ht : 0 ≤ t := add_nonneg (inv_nonneg.mpr hP.le) (div_nonneg hd₀ (Real.sqrt_nonneg _))
  by_cases hlarge : cutoff ≤ a.P
  · have hseam : (j : ℝ) / a.P ≤ ε := by
      have h : (j : ℝ) / ε < a.P :=
        hP₂.trans_le (by exact_mod_cast (le_max_right P₁ P₂).trans hlarge)
      apply (div_le_iff₀ hP).mpr
      simpa only [mul_comm] using ((div_lt_iff₀ hε).mp h).le
    obtain ⟨b, hb, hweights⟩ := a.normalized.2
    have hw (p : Fin a.P) : a.weights p = b * f ((p.val : ℝ) / a.P) := by
      rw [← ha, hweights p]
    have hb₀ := hNorm a.P ((le_max_left P₁ P₂).trans hlarge) b hb
      (by simpa only [← hw] using a.normalized.1)
    let F : ℝ → x.H.E := fun s =>
      f s • V.displacement (Real.sqrt ((a.P : ℝ) * s) • d) V.vac
    obtain ⟨hDiff, hDeriv⟩ := hProf V hd hStone a.P
    refine (pilot_arm_columns_chord_moment_le a
      (fun p => V.displacement (Real.sqrt p.val • d) V.vac) F Φ j hb.le hb₀ hseam hε₁
      (fun s hs => ?_) (fun s hs => ?_) (fun p => ?_) hDiff hDeriv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht _))
    · simp only [F, hleft _ hs, zero_smul]
    · simp only [F, hright _ hs, zero_smul]
    · have h : (a.P : ℝ) * ((p.val : ℝ) / a.P) = p.val := mul_div_cancel₀ _ hP.ne'
      dsimp only [F]
      rw [hw p, h]
      change (b * f ((p.val : ℝ) / a.P)) • (V.displacement (Real.sqrt p.val • d) V.vac) = _
      exact mul_smul _ _ _
  · have hCount : (a.P : ℝ) ≤ cutoff := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hlarge))
    have hTwo : (2 : ℝ) ≤ (2 * (cutoff : ℝ)) * t := by
      calc
        _ ≤ (2 * (cutoff : ℝ)) * (a.P : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv]
          exact (le_div_iff₀ hP).mpr (mul_le_mul_of_nonneg_left hCount (by norm_num))
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (div_nonneg hd₀ (Real.sqrt_nonneg _))) (by positivity)
    have hUnit (q : Fin a.P) : ‖pilotIdealArmColumn a V Φ d q‖ = 1 := by
      rw [pilotIdealArmColumn, norm_smul, (V.displacement _).norm_map, V.vac_norm]
      simp [cis, Complex.norm_exp]
    calc
      _ ≤ ∑ m : Fin a.P, ((2 * (cutoff : ℝ)) * t) ^ (2 * j) *
          ‖pilotArmColumns a (pilotIdealArmColumn a V Φ d) m‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro m _
        have hChord : ‖pilotCyclicOutcome m - cis (-Φ)‖ ≤ 2 := by
          simpa [pilotCyclicOutcome, cis, Complex.norm_exp, one_add_one_eq_two] using
            (norm_sub_le (pilotCyclicOutcome m) (cis (-Φ)))
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hChord.trans hTwo) _) (sq_nonneg _)
      _ = ((2 * (cutoff : ℝ)) ^ (2 * j)) * t ^ (2 * j) := by
        rw [← Finset.mul_sum, pilot_arm_columns_normalized a _ hUnit, mul_one, mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht _)

/-- A single constant for the bump and order works at every native prefix,
including small registers, uniformly in scaling, plan and parameter member. -/
theorem pilot_ideal_kernel_moment_all (f : ℝ → ℝ) (hf : ∀ j : ℕ, ContDiff ℝ j f)
    (hs : tsupport f ⊆ Set.Ioo 0 1) (hne : ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t ≠ 0) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} {L C : ℝ},
      ∀ (T : PilotPlan w P N L C) (S : History → Tangent) (β : P.box)
        (V : Sectors x.H), x.F = V.fock c.hbar →
      ∀ (d : Fin 6 → Record → Amp) (henabled : ∀ i r, T.authorized i r)
        (i : Fin 6) (r : ↥(histories T i.val)),
        let a := T.arms i r.val
        a.sample = f → Amplitude (d i r.val) →
        (∑ m : Fin a.P, (pilotIdealKernel T S β V d henabled).weight i r.val m.val *
          (pilotConditionalChord S T β i r.val m.val) ^ p) ≤
          B * (((a.P : ℝ)⁻¹ + normAmp (d i r.val) / Real.sqrt a.P) / |divisor T r.val i|) ^ p := by
  obtain ⟨B, hB, hEven⟩ := pilot_ideal_even_all (w := w) f hf hs hne p
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro N L C T S β V hF d henabled i r
  dsimp only
  intro hf' hd
  let a := T.arms i r.val
  let t := (a.P : ℝ)⁻¹ + normAmp (d i r.val) / Real.sqrt a.P
  let Φ := Canonical.Stations.phase S P a β.val
  have hStone := w.ordinary (d i r.val) hd
  rw [hF] at hStone
  have ht : 0 ≤ t := by dsimp only [t, normAmp]; positivity
  apply pilot_conditional_chord_of_even (pilotIdealKernel T S β V d henabled) (S := S)
    β i r p hB (div_nonneg ht (abs_nonneg _))
  have he (m : Fin a.P) :
      pilotConditionalChord S T β i r.val m.val =
        ‖pilotCyclicOutcome m - cis (-Φ)‖ / |divisor T r.val i| := by
    simp only [pilotConditionalChord, pilotCyclicOutcome, Φ, a, norm_div, Complex.norm_real,
      Real.norm_eq_abs]
  simp_rw [he, pilot_ideal_kernel_weight, div_pow, ← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
  simpa only [a, Φ, t, mul_comm] using hEven L a hf' V hd hStone Φ

end QG.Scalar.Measurements.Stations
