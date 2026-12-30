import QG.Canonical.Gate
import QG.Geometry.Constraints.Gauge

/-! The common Newton constant and the passage from a signed tensor
contrast to its squared calibration. The outer limit keeps the
laboratory size variable at each fixed positive amplitude and time. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel

def measuredNewton (c : Constants) : ℝ := c.G

theorem measuredNewton_eq (c : Constants) : measuredNewton c = c.G := rfl

private theorem tensor_scale_identity (c : Constants) : c.kappa ^ 2 / (32 * Real.pi) = c.G := by
  rw [QG.Geometry.kappa_sq, Constants.gamma]
  field_simp [Real.pi_ne_zero]
  ring

/-- Convert a bound on the signed readout to a strictly positive
contrast and a bound on the error of the squared readout. -/
theorem tensor_calibration_of_signed_bound {c : Constants} {x : Realized c} (w : Field x)
    {f : Test} {e : TT} {a t L E : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hforce : 0 < forcePair f e)
    (hsmall : E < c.kappa) (hunit : E ≤ 1)
    (hread : |2 * tensorContrast w f e a t L / (a^2 * t * forcePair f e) - c.kappa| ≤ E) :
    0 < tensorContrast w f e a t L ∧
    |timedTensor w f e a t L - measuredNewton c| ≤
      ((1 + 2 * c.kappa) / (32 * Real.pi)) * E := by
  let q := 2 * tensorContrast w f e a t L / (a^2 * t * forcePair f e)
  change |q - c.kappa| ≤ E at hread
  have hp := (abs_le.mp hread).1
  have hq : 0 < q := by linarith
  have hden : 0 < a^2 * t * forcePair f e := by positivity
  have hpi : 0 < 32 * Real.pi := by positivity
  refine ⟨?_, ?_⟩
  · exact (mul_pos_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num)).mp
      ((div_pos_iff_of_pos_right hden).mp hq)
  · have hfactor : |q + c.kappa| ≤ 1 + 2 * c.kappa := by
      rw [abs_of_pos (add_pos hq (QG.Geometry.kappa_pos c))]
      linarith [(abs_le.mp hread).2]
    change |q ^ 2 / (32 * Real.pi) - c.G| ≤ _
    rw [← tensor_scale_identity c, ← sub_div, show q ^ 2 - c.kappa ^ 2 =
      (q - c.kappa) * (q + c.kappa) by ring, abs_div, abs_mul, abs_of_pos hpi]
    calc
      _ ≤ E * (1 + 2 * c.kappa) / (32 * Real.pi) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hread hfactor (abs_nonneg _) ((abs_nonneg _).trans hread)) hpi.le
      _ = _ := by ring

/-- Preserve the positive sign and the fixed-`(a,t)` inner limit together when passing from
the response estimate to the measured Newton dial. -/
theorem tensor_eventually_of_response {c : Constants} {x : Realized c} (w : Field x)
    {f : Test} {e : TT} {B : ℝ} (hB : 0 < B) (hforce : 0 < forcePair f e)
    (hresponse : ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      ∀ᶠ L in atTop,
        |2 * tensorContrast w f e y.1 y.2 L / (y.1^2 * y.2 * forcePair f e) - c.kappa| ≤
          B * (y.1^2 + y.2^2)) :
    ∀ᶠ y in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      ∀ᶠ L in atTop,
        0 < tensorContrast w f e y.1 y.2 L ∧
        |2 * tensorContrast w f e y.1 y.2 L / (y.1^2 * y.2 * forcePair f e) - c.kappa| ≤
          B * (y.1^2 + y.2^2) ∧
        |timedTensor w f e y.1 y.2 L - measuredNewton c| ≤
          (((1 + 2 * c.kappa) / (32 * Real.pi)) * B) * (y.1^2 + y.2^2) := by
  let ε := min 1 c.kappa / (2 * B)
  have hε : 0 < ε := div_pos (lt_min (by norm_num) (QG.Geometry.kappa_pos c)) (by positivity)
  have hSmall₀ : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a^2 < ε := by
    apply nhdsWithin_le_nhds
    exact ((continuous_id.pow 2).continuousAt.eventually_lt continuousAt_const)
      (by simpa using hε)
  have hPos : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hp := (hPos.and hSmall₀).prod_mk (hPos.and hSmall₀)
  filter_upwards [hp, hresponse] with y hy hR
  obtain ⟨⟨ha, hsmallA⟩, ⟨ht, hsmallT⟩⟩ := hy
  have hA : y.1^2 * (2 * B) < min 1 c.kappa :=
    (lt_div_iff₀ (by positivity)).mp hsmallA
  have hT : y.2^2 * (2 * B) < min 1 c.kappa :=
    (lt_div_iff₀ (by positivity)).mp hsmallT
  have hsmall : B * (y.1^2 + y.2^2) < min 1 c.kappa := by linarith
  have hk := hsmall.trans_le (min_le_right ..)
  have hu := hsmall.le.trans (min_le_left ..)
  filter_upwards [hR] with L hL
  obtain ⟨hs, hsq⟩ := tensor_calibration_of_signed_bound w ha ht hforce hk hu hL
  exact ⟨hs, hL, by simpa only [mul_assoc] using hsq⟩

end QG.Scalar.Laboratory
