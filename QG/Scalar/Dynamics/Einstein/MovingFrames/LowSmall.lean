import QG.Scalar.Dynamics.Einstein.MovingFrames.SecondForm
import QG.Scalar.Dynamics.Einstein.MovingFrames.InteriorPrice
import QG.Scalar.Fields.Probes.Moments.ResponseFittedLowBand

/-! Small strengths on the bottom incident band. Phase derivatives
are tested along moving points of the actual signed segment. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Recognition

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c}

/-- Comparison of a twice operated column with its fitted phase on one
annulus. The cap cuts the last annulus at the actual threshold. -/
def ResponseOperated (w : Field x) (s : TestsAtMarks) (L b M : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → R ≤ L ^ (2/3 : ℝ) → ∀ v : x.H.E,
    (∀ᵐ r ∂x.F.energy.law v, R ≤ 1+r ∧ r ≤ 2*R ∧ r ≤ L ^ (2/3 : ℝ)) →
    ∀ a : x.H.E, let F (r : ℝ) := ⟪a, quantumResponse w s L r v⟫_ℂ
    ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (b*t) ∧ ∃ y : ℂ,
      HasDerivAt (deriv F) y (b*t) ∧
      ‖y - iteratedDeriv 2 (fun r => cis (p r)) (b*t) * ⟪a,v⟫_ℂ‖ ≤
        (M / L * R ^ (9/2 : ℝ)) * ‖a‖ * ‖v‖

/-- `sp:II:dy:response-fit`, restricted to the three jets used in the small-strength
comparison. The test can be frozen at zero outside it. -/
def ResponsePhaseJets (e : Canonical.Background x) (s : TestsAtMarks)
    (p : ℕ → ℝ → ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ t : ℕ → ℝ, (∀ n, t n ∈ Icc (0 : ℝ) 1) →
    (∀ᶠ n in atTop, ContDiffAt ℝ 2 (p n) (b n * t n)) ∧
    Tendsto (fun n => p n (b n * t n)) atTop (𝓝 0) ∧
    Tendsto (fun n => deriv (p n) (b n * t n)) atTop
      (𝓝 (deriv (classicalResponsePhase e s) 0)) ∧
    Tendsto (fun n => iteratedDeriv 2 (p n) (b n * t n)) atTop
      (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0))

theorem response_low_small (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E)
    (hD : ∀ L, 1 ≤ L → SlopeAt w s L (D L)) {L b M : ℕ → ℝ}
    (hSmall : SmallSignal L b) (small : ℕ → Prop) [DecidablePred small]
    (p : ℕ → ℝ → ℝ) (hJets : ResponsePhaseJets e s p (fun n => if small n then b n else 0))
    (hM : subpower atTop L M 0)
    (hFit : ∀ᶠ n in atTop, small n → 0 ≤ M n ∧ ResponseOperated w s (L n) (b n) (M n) (p n)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ δ n ∧
      (small n → ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(2/3 : ℝ)) →
        Graph (x.F.energy.power (46/15)) v z →
        ‖Canonical.residual w e s D (L n) (b n) v‖ ≤ δ n * ‖z‖) := by
  obtain ⟨ε, hε, hScalar⟩ := response_phase_second_uniform e s (p := p)
    (b := fun n => if small n then b n else 0) hJets
  let q := (2 : ℝ)^(-(46/15) : ℝ)
  let Q := (2 : ℝ)^(43/30 : ℝ)
  let δ (n : ℕ) := (1 + (1-q)⁻¹) * ε n + (1 + Q / (Q-1)) * M n * (L n)^(-(2/45) : ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h₁ := hε.const_mul (1 + (1-q)⁻¹)
    have h₂ := (response_subpower_decay hSmall.1 hM
      (by norm_num : (0 : ℝ) < 2/45)).const_mul (1 + Q / (Q-1))
    simpa only [δ, mul_assoc, mul_zero, add_zero] using h₁.add h₂
  refine ⟨fun n => |δ n|, by simpa only [abs_zero] using hδ.abs, ?_⟩
  have hNonzero : ∀ᶠ n in atTop, b n ≠ 0 := hSmall.2.eventually self_mem_nhdsWithin
  filter_upwards [hSmall.1.eventually_ge_atTop (1 : ℝ), hNonzero, hFit, hScalar]
    with n hL hb hFit hScalar
  refine ⟨abs_nonneg _, fun hs v z hv hz => ?_⟩
  obtain ⟨hM₀, hOp⟩ := hFit hs
  obtain ⟨hε₀, hScalar⟩ := hScalar
  rw [ite_eq_left hs] at hScalar
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self (δ n)) (norm_nonneg _))
  exact response_fitted_lowBand_of_annuli w e s D hL hb hε₀ hM₀ (hD _ hL)
    (fun R hR hCap u hu a => response_second_form_of_fit w e s a u (p n)
      (hOp R hR hCap u hu a) hScalar) hv hz

end QG.Scalar.Fields
