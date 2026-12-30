import QG.Scalar.Measurements.Survey.Estimation.PilotChordMoment
import QG.Scalar.Measurements.Survey.Estimation.PilotChordMomentNormalization
import QG.Scalar.Measurements.Survey.Estimation.PilotChordMomentProfile

/-! Cyclicity for the ordinary displaced vacuum on an arm. -/

noncomputable section

open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.Stations QG.Recognition

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- For a fixed nonzero inner bump and order j, the displaced-vacuum
columns satisfy the even chord bound uniformly for large registers, all
residual amplitudes and central phases, and any common endpoint unitary. -/
theorem pilot_arm_columns_vacuum_chord_moment (f : ℝ → ℝ) (hf : ∀ j : ℕ, ContDiff ℝ j f)
    (hs : tsupport f ⊆ Set.Ioo 0 1) (hne : ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t ≠ 0) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ P₀ : ℕ, ∀ (a : Arm w L), P₀ ≤ a.P → a.sample = f →
      ∀ (S : Sectors x.H) {d : Amp}, Amplitude d →
      ∀ {A : Spectrum x.H}, Stone A (fun t => S.displacement (t • d)) →
      ∀ (U : Unitary x.H x.H) (Φ : ℝ),
        (∑ m : Fin a.P, ‖pilotCyclicOutcome m - cis (-Φ)‖ ^ (2 * j) *
          ‖pilotArmColumns a (fun p => cis (-(p.val : ℝ) * Φ) •
            U (S.displacement (Real.sqrt p.val • d) S.vac)) m‖ ^ 2) ≤
          C * ((a.P : ℝ)⁻¹ + normAmp d / Real.sqrt a.P) ^ (2 * j) := by
  obtain ⟨ε, hε, hε₁, hleft, hright⟩ := pilot_sample_margin hs
  obtain ⟨B₀, _, P₁, hNorm⟩ := pilot_sample_normalization (hf 0).continuous hne
  obtain ⟨M, _, hProf⟩ := pilot_displaced_profile (H := x.H) f hf hε hε₁ hleft hright j
  obtain ⟨P₂, hP₂⟩ := exists_nat_gt ((j : ℝ) / ε)
  refine ⟨(B₀ * M) ^ 2, sq_nonneg _, max P₁ P₂, ?_⟩
  intro a hlarge ha S d hd A hstone U Φ
  have hP : (0 : ℝ) < a.P := by exact_mod_cast a.levels_positive
  have hseam : (j : ℝ) / a.P ≤ ε := by
    have ht : (j : ℝ) / ε < a.P :=
      hP₂.trans_le (by exact_mod_cast (le_max_right P₁ P₂).trans hlarge)
    apply (div_le_iff₀ hP).mpr
    simpa only [mul_comm] using ((div_lt_iff₀ hε).mp ht).le
  obtain ⟨B, hB, hweights⟩ := a.normalized.2
  have hweight (p : Fin a.P) : a.weights p = B * f ((p.val : ℝ) / a.P) := by
    rw [← ha, hweights p]
  have hB₀ : B ≤ B₀ / Real.sqrt a.P := hNorm a.P ((le_max_left P₁ P₂).trans hlarge) B hB
    (by simpa only [← hweight] using a.normalized.1)
  let T : x.H.E →ₗᵢ[ℝ] x.H.E :=
    ⟨(unitaryOp U).toLinearMap.restrictScalars ℝ, U.norm_map⟩
  let V : Fin a.P → x.H.E := fun p => U (S.displacement (Real.sqrt p.val • d) S.vac)
  let F₀ : ℝ → x.H.E := fun t => f t • S.displacement (Real.sqrt ((a.P : ℝ) * t) • d) S.vac
  let F : ℝ → x.H.E := T ∘ F₀
  obtain ⟨hDiff₀, hDeriv₀⟩ := hProf S hd hstone a.P
  have hDiff : ContDiff ℝ j F := T.toContinuousLinearMap.contDiff.comp hDiff₀
  have hDeriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 2) :
      ‖iteratedDeriv j F t‖ ≤ M * (1 + Real.sqrt a.P * normAmp d) ^ j := by
    have he := T.norm_iteratedFDeriv_comp_left (x := t) (i := j)
      hDiff₀.contDiffAt (show (j : ℕ∞ω) ≤ j from le_rfl)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at he
    exact he.le.trans (hDeriv₀ t ht)
  refine pilot_arm_columns_chord_moment_le a V F Φ j hB.le hB₀ hseam hε₁
    (fun t ht => ?_) (fun t ht => ?_) (fun p => ?_) hDiff hDeriv
  · simp only [F, Function.comp_apply, F₀, hleft t ht, zero_smul, map_zero]
  · simp only [F, Function.comp_apply, F₀, hright t ht, zero_smul, map_zero]
  · have ht : (a.P : ℝ) * ((p.val : ℝ) / a.P) = p.val := mul_div_cancel₀ _ hP.ne'
    rw [hweight p]
    change (B * f ((p.val : ℝ) / a.P)) • V p = B • T
      (f ((p.val : ℝ) / a.P) • S.displacement
        (Real.sqrt ((a.P : ℝ) * ((p.val : ℝ) / a.P)) • d) S.vac)
    rw [ht, T.map_smul, mul_smul]
    rfl

/-- The even chord moment for an endpoint factorization of the literal arm. -/
theorem pilot_arm_vacuum_chord_moment (f : ℝ → ℝ) (hf : ∀ j : ℕ, ContDiff ℝ j f)
    (hs : tsupport f ⊆ Set.Ioo 0 1) (hne : ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t ≠ 0) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ P₀ : ℕ, ∀ (a : Arm w L), P₀ ≤ a.P → a.sample = f →
      ∀ (S : Sectors x.H) {d : Amp}, Amplitude d →
      ∀ {A : Spectrum x.H}, Stone A (fun t => S.displacement (t • d)) →
      ∀ (v : x.H.E) (U : Unitary x.H x.H) (Φ : ℝ),
        (∀ p, a.U p (L * a.stop) v =
          cis (-(p.val : ℝ) * Φ) • U (S.displacement (Real.sqrt p.val • d) S.vac)) →
        (∑ m : Fin a.P, ‖pilotCyclicOutcome m - cis (-Φ)‖ ^ (2 * j) *
          ‖a.branch m.val v‖ ^ 2) ≤
          C * ((a.P : ℝ)⁻¹ + normAmp d / Real.sqrt a.P) ^ (2 * j) := by
  obtain ⟨B, hB, P₀, h⟩ := pilot_arm_columns_vacuum_chord_moment (w := w) (L := L) f hf hs hne j
  refine ⟨B, hB, P₀, ?_⟩
  intro a hP ha S d hd A hstone v U Φ hV
  simp_rw [pilot_arm_branch_eq_columns, hV]
  exact h a hP ha S hd hstone U Φ

end QG.Scalar.Measurements.Stations
