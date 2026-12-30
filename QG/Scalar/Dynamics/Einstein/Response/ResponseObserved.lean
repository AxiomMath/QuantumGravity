import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadDatum
import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadOverlap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Read the phase of a broad response comparison from its vacuum matrix element. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private response_phase_shrinks response_phase_congr response_vacuum_law from QG.Scalar.Dynamics.Einstein.Response.ResponseBroadOverlap

set_option autoImplicit false

private theorem response_arg_chord (z : ℂ) (q : ℝ) :
    ‖cis z.arg - cis q‖ ≤ 2 * ‖z - cis q‖ := by
  have hUnit (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_I_mul_ofReal t
  have hPolar : (‖z‖ : ℂ) * cis z.arg = z := by
    simpa only [cis, mul_comm Complex.I (z.arg : ℂ)] using Complex.norm_mul_exp_arg_mul_I z
  have hSub : cis z.arg - z = ((1 - ‖z‖ : ℝ) : ℂ) * cis z.arg := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, hPolar]
  have hRadial : ‖cis z.arg - z‖ ≤ ‖z - cis q‖ := calc
    _ = |‖z‖ - 1| := by
      rw [hSub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hUnit, mul_one, abs_sub_comm 1 ‖z‖]
    _ ≤ _ := by
      simpa only [hUnit] using abs_norm_sub_norm_le z (cis q)
  calc
    _ ≤ ‖cis z.arg - z‖ + ‖z - cis q‖ := norm_sub_le_norm_sub_add_norm_sub _ z _
    _ ≤ _ := by rw [two_mul]; exact add_le_add hRadial le_rfl

/-- The actual vacuum argument has the divided limit and gives the comparison
on each subpower incident band. -/
theorem ResponseBroadDatum.observed {c : Constants} {x : Realized c}
    {w : Field x} {e : Canonical.Background x} {s : TestsAtMarks} {L b : ℕ → ℝ}
    (h : ResponseBroadDatum w e s L b) (hs : SmallSignal L b)
    (slow : subpower atTop L (fun n => (b n)⁻¹) 0) :
    let p := fun n => responseObservedPhase w s (L n) (b n)
    Tendsto (fun n => (p n - b n * deriv (classicalResponsePhase e s) 0) / (b n)^2)
      atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)) ∧
    ∀ R : ℕ → ℝ, subpower atTop L R 0 → (∀ᶠ n in atTop, 1 ≤ R n) →
      ∀ᶠ n in atTop, ∀ v : x.H.E, (∀ᵐ q ∂x.F.energy.law v, q ≤ R n) →
        ‖quantumResponse w s (L n) (b n) v - cis (p n) • v‖ ≤
          (L n)^(1/2 : ℝ) / L n * ‖v‖ := by
  intro p
  obtain ⟨q, hq, hBroad⟩ := h
  let z (n : ℕ) := ⟪x.o, quantumResponse w s (L n) (b n) x.o⟫_ℂ
  let E (n : ℕ) := (L n)^(-(1/2) : ℝ)
  have hScale {n : ℕ} (hl : 0 < L n) : (L n)^(1/2 : ℝ) / L n = E n := calc
    _ = (L n)^(1/2 : ℝ) / (L n)^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hl]; norm_num [E]
  have hENonneg {n : ℕ} (hl : 0 < L n) : 0 ≤ E n := Real.rpow_nonneg hl.le _
  have hq₀ := response_phase_shrinks hs hq
  have hOne : subpower atTop L (fun _ => 1) 0 := by
    intro ε hε
    filter_upwards [hs.1.eventually_ge_atTop (1 : ℝ)] with n hLn
    simpa only [abs_one, zero_add] using Real.one_le_rpow hLn hε.le
  have hVacNorm : ‖x.o‖ = 1 := QG.Cutoffs.vacuumNorm x.D
  have hVacInner : ⟪x.o, x.o⟫_ℂ = 1 := by
    norm_num [inner_self_eq_norm_sq_to_K, hVacNorm]
  have hVac := hBroad (fun _ => 1) hOne (Eventually.of_forall fun _ => le_rfl)
  have hMatrix : ∀ᶠ n in atTop, ‖z n - cis (q n)‖ ≤ E n / 4 := by
    filter_upwards [hVac, hs.1.eventually_gt_atTop 0] with n hn hl
    calc
      _ = ‖⟪x.o, quantumResponse w s (L n) (b n) x.o - cis (q n) • x.o⟫_ℂ‖ := by
        simp only [z, inner_sub_right, inner_smul_right, hVacInner, mul_one]
      _ ≤ ‖quantumResponse w s (L n) (b n) x.o - cis (q n) • x.o‖ := by
        simpa only [hVacNorm, one_mul] using norm_inner_le_norm (𝕜 := ℂ) x.o
          (quantumResponse w s (L n) (b n) x.o - cis (q n) • x.o)
      _ ≤ _ := by simpa only [hScale hl, hVacNorm, mul_one] using hn x.o (response_vacuum_law x)
  have hChord : ∀ᶠ n in atTop, ‖cis (p n) - cis (q n)‖ ≤ E n / 2 := by
    filter_upwards [hMatrix] with n hn
    exact (response_arg_chord (z n) (q n)).trans (by linarith)
  have hE₀ : Tendsto E atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hs.1
  have hMatrix₀ : Tendsto (fun n => z n - cis (q n)) atTop (𝓝 0) :=
    squeeze_zero_norm' hMatrix (by simpa only [zero_div] using hE₀.div_const 4)
  have hCis : Continuous cis :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hCis₁ : Tendsto (fun n => cis (q n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
      hCis.continuousAt.tendsto.comp hq₀
  have hz₁ : Tendsto z atTop (𝓝 1) := by
    simpa only [zero_add, sub_add_cancel] using hMatrix₀.add hCis₁
  have hp₀ : Tendsto p atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.arg_one, p, responseObservedPhase, z] using
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hz₁
  constructor
  · apply response_phase_congr hs slow hq hp₀
    filter_upwards [hChord,hs.1.eventually_gt_atTop 0] with n hn hl
    dsimp only
    rw [hScale hl]
    linarith [hENonneg hl]
  · intro R hR hR₁
    filter_upwards [hBroad R hR hR₁, hChord, hs.1.eventually_gt_atTop 0] with n hn hChord hl
    intro v hv
    have hFit := hn v hv
    rw [hScale hl] at hFit ⊢
    have hPhase : ‖cis (q n) • v - cis (p n) • v‖ ≤ (E n / 2) * ‖v‖ := by
      rw [← sub_smul, norm_smul, norm_sub_rev (cis (q n))]
      exact mul_le_mul_of_nonneg_right hChord (norm_nonneg v)
    calc
      _ ≤ ‖quantumResponse w s (L n) (b n) v - cis (q n) • v‖ +
          ‖cis (q n) • v - cis (p n) • v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (E n / 4) * ‖v‖ + (E n / 2) * ‖v‖ := add_le_add hFit hPhase
      _ = (E n / 4 + E n / 2) * ‖v‖ := by rw [add_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hENonneg hl]) (norm_nonneg v)

end QG.Scalar.Fields
