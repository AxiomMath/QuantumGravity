import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveBounds
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! One open strength interval for the full signed history. The third
derivative times its width tends to zero at each fixed label order. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

def responseRoot (W : Windows) (l : ℝ) : ℝ :=
  Real.sqrt (1 + (W.stage (l^5) : ℝ))

def responseWidth (g : ℝ) : ℝ := (g^3)⁻¹

theorem response_root_one (W : Windows) (l : ℝ) : 1 ≤ responseRoot W l :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem response_root_large (W : Windows) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => responseRoot W (L n)) atTop atTop := by
  have hStage : Tendsto (fun n => (W.stage ((L n)^5) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp
      ((tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL))
  exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_left zero_le_one) hStage)

theorem response_root_slow (W : Windows) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    subpower atTop L (fun n => responseRoot W (L n)) 0 := by
  simpa only [openingRadius, one_div, inv_inv, responseRoot] using opening_radius_slow W one_pos hL

theorem response_width_pos {g : ℝ} (hg : 1 ≤ g) : 0 < responseWidth g := by
  unfold responseWidth
  positivity

theorem response_width_le {g : ℝ} (hg : 1 ≤ g) : responseWidth g ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ hg)

variable {G : ℕ → ℝ}

theorem response_width_small (hG : Tendsto G atTop atTop) :
    Tendsto (fun n => responseWidth (G n)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hG)

theorem response_width_cost (hG : Tendsto G atTop atTop) :
    Tendsto (fun n => G n ^ 2 * responseWidth (G n)) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp hG).congr'
  filter_upwards [hG.eventually_gt_atTop 0] with n hn
  change (G n)⁻¹ = _
  unfold responseWidth
  field_simp

theorem response_width_root (hG : Tendsto G atTop atTop) :
    Tendsto (fun n => G n * responseWidth (G n)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (response_width_cost hG)
  · filter_upwards [hG.eventually_ge_atTop 1] with n hn
    exact mul_nonneg (zero_le_one.trans hn) (response_width_pos hn).le
  · filter_upwards [hG.eventually_ge_atTop 1] with n hn
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hn) hn)
      (response_width_pos hn).le

def responseLabel (m : ℕ) (x : Amp) : RealFrameAmbient :=
  ampLp (weightAmp (labelWeight m) x)

/-- All weighted representatives are smooth on the same interval. For
each fixed order its quantitative estimate holds on a tail of scales. -/
structure ResponseCurve (G : ℕ → ℝ) (x : ℕ → ℝ → Amp) : Prop where
  regular : ∀ᶠ n in atTop, ∀ u, |u| < responseWidth (G n) →
    Amplitude (x n u) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (x n u)) ∧
      ContDiffAt ℝ 3 (fun t => responseLabel m (x n t)) u
  price : ∀ m, ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ u, |u| < responseWidth (G n) →
    ResponseCurveBound (G n) D (fun t => responseLabel m (x n t)) u

theorem response_near {u g : ℝ} (hu : |u| < responseWidth g) :
    ∀ᶠ t in 𝓝 u, |t| < responseWidth g :=
  continuousAt_id.abs.eventually (gt_mem_nhds hu)

theorem ResponseCurve.size {x : ℕ → ℝ → Amp} (h : ResponseCurve G x) (m : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ u, |u| < responseWidth (G n) →
      normAmp (weightAmp (labelWeight m) (x n u)) ≤ D * |u| := by
  obtain ⟨D,hD,hp⟩ := h.price m
  refine ⟨D,hD,?_⟩
  filter_upwards [h.regular,hp] with n hn hc u hu
  rw [← ampLp_norm ((hn u hu).2 m).1]
  exact (hc u hu).value

end QG.Scalar.Dynamics.Einstein
