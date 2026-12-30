import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Dynamics.Einstein.MovingFrames.PhaseSecond

/-! Transfer from fitted phase derivatives to the centered second form. -/

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition

set_option autoImplicit false

/-- The annular error for the fitted form and the scalar error relative
to the classical response add in the centered second form. -/
theorem response_second_form_of_fit {c : Constants} {x : Realized c}
    (w : Field x) (e : Canonical.Background x) (s : TestsAtMarks)
    {L b R M δ : ℝ} (a v : x.H.E) (p : ℝ → ℝ)
    (hFit : let F (r : ℝ) := ⟪a, quantumResponse w s L r v⟫_ℂ
      ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (b * t) ∧ ∃ y : ℂ,
        HasDerivAt (deriv F) y (b * t) ∧
        ‖y - iteratedDeriv 2 (fun r => cis (p r)) (b * t) * ⟪a,v⟫_ℂ‖ ≤
          (M / L * R ^ (9 / 2 : ℝ)) * ‖a‖ * ‖v‖)
    (hScalar : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv 2 (fun r => cis (p r)) (b * t) -
        iteratedDeriv 2 (Canonical.classicalResponse e s) 0‖ ≤ δ) :
    ResponseSecondFormBound w e s L b a v ((δ + M / L * R ^ (9 / 2 : ℝ)) * ‖a‖ * ‖v‖) := by
  intro t ht
  obtain ⟨hDiff, y, hy, hError⟩ := hFit t ht
  refine ⟨hDiff, y, hy, ?_⟩
  let P := iteratedDeriv 2 (fun r => cis (p r)) (b * t)
  let C := iteratedDeriv 2 (Canonical.classicalResponse e s) 0
  have hScalarBound : ‖P - C‖ ≤ δ := hScalar t ht
  have hShift : ‖(P - C) * ⟪a,v⟫_ℂ‖ ≤ δ * (‖a‖ * ‖v‖) := by
    rw [norm_mul]
    exact mul_le_mul hScalarBound (norm_inner_le_norm a v) (norm_nonneg _)
      ((norm_nonneg (P - C)).trans hScalarBound)
  change ‖y - (C / 2) * (2 * ⟪a,v⟫_ℂ)‖ ≤ _
  rw [show y - (C / 2) * (2 * ⟪a,v⟫_ℂ) =
    (y - P * ⟪a,v⟫_ℂ) + (P - C) * ⟪a,v⟫_ℂ by ring]
  exact ((norm_add_le _ _).trans (add_le_add hError hShift)).trans_eq (by ring)

/-- Phase-jet convergence along every moving point on the signed segment
gives a single vanishing scalar error for the entire segment. -/
theorem response_phase_second_uniform {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (s : TestsAtMarks) {p : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hJets : ∀ t : ℕ → ℝ, (∀ n, t n ∈ Icc (0 : ℝ) 1) →
      (∀ᶠ n in atTop, ContDiffAt ℝ 2 (p n) (b n * t n)) ∧
      Tendsto (fun n => p n (b n * t n)) atTop (𝓝 0) ∧
      Tendsto (fun n => deriv (p n) (b n * t n)) atTop
        (𝓝 (deriv (classicalResponsePhase e s) 0)) ∧
      Tendsto (fun n => iteratedDeriv 2 (p n) (b n * t n)) atTop
        (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0))) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ δ n ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv 2 (fun r => cis (p n r)) (b n * t) -
        iteratedDeriv 2 (Canonical.classicalResponse e s) 0‖ ≤ δ n := by
  classical
  let C := iteratedDeriv 2 (Canonical.classicalResponse e s) 0
  let err (n : ℕ) (t : ℝ) := ‖iteratedDeriv 2 (fun r => cis (p n r)) (b n * t) - C‖
  have hZero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hUniform (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, err n t < ε := by
    have hPick (n : ℕ) : ∃ t ∈ Icc (0 : ℝ) 1,
        (∀ r ∈ Icc (0 : ℝ) 1, err n r < ε) ∨ ε ≤ err n t := by
      by_cases hAll : ∀ r ∈ Icc (0 : ℝ) 1, err n r < ε
      · exact ⟨0, hZero, Or.inl hAll⟩
      · push Not at hAll
        obtain ⟨t, ht, hBad⟩ := hAll
        exact ⟨t, ht, Or.inr hBad⟩
    choose t ht hPick using hPick
    obtain ⟨hSmooth, hPhase, hFirst, hSecond⟩ := hJets t ht
    have hLimit := response_phase_second e s hSmooth hPhase hFirst hSecond
    have hSmall : ∀ᶠ n in atTop, err n (t n) < ε := by
      simpa only [err, C, dist_eq_norm] using Metric.tendsto_nhds.mp hLimit ε hε
    filter_upwards [hSmall] with n hn
    exact (hPick n).resolve_right (not_le.mpr hn)
  let values (n : ℕ) := err n '' Icc (0 : ℝ) 1
  let δ (n : ℕ) := sSup (values n)
  have hMem (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : err n t ∈ values n :=
    mem_image_of_mem _ ht
  have hValues (n : ℕ) {D : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, err n t < D) :
      ∀ q ∈ values n, q ≤ D := by
    intro q hq
    obtain ⟨t, ht, he⟩ := hq
    exact he ▸ (h t ht).le
  have hBound : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, err n t ≤ δ n := by
    filter_upwards [hUniform 1 zero_lt_one] with n hn t ht
    have hBdd : BddAbove (values n) := ⟨1, hValues n hn⟩
    exact le_csSup hBdd (hMem n t ht)
  have hNonneg : ∀ᶠ n in atTop, 0 ≤ δ n := by
    filter_upwards [hBound] with n hn
    exact (norm_nonneg _).trans (hn 0 hZero)
  refine ⟨δ, ?_, hNonneg.and hBound⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hNonneg, hUniform (ε / 2) (half_pos hε)] with n hn hSmall
  have hUpper : δ n ≤ ε / 2 :=
    csSup_le ⟨err n 0, hMem n 0 hZero⟩ (hValues n hSmall)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact hUpper.trans_lt (half_lt_self hε)

end QG.Scalar.Fields
