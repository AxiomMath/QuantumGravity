import QG.Scalar.Fields.Returns.Closing.RareReturnWickComoving
import QG.Scalar.Geometry.Normalization.RecenterDyadicBound

/-! Volume V · Comparison. Measure momenta in the frame of the physical receiver. At a
surviving shear scale r, t = r/L controls all three legs even for input labels extending to
zero frequency. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open Boson Fields
open private cutoff_scale from QG.Scalar.Fields.Returns.Closing.RareReturnAnnularScale

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

def scaleCost (L : ℝ) := 12 + Real.log (2 + L)

theorem scaleCost_one {L : ℝ} (hL : 0 < L) : 1 ≤ scaleCost L := by
  unfold scaleCost
  linarith [Real.log_nonneg (show 1 ≤ 2 + L by linarith)]

private theorem log_product {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    Real.sqrt (Real.log (2 + L*t)) ≤ scaleCost L * (max 1 t) ^ (1/8:ℝ) := by
  let u := max 1 t
  have hu : 1 ≤ u := le_max_left _ _
  have h₀ := zero_lt_one.trans_le hu
  have h₁ : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith)
  have h₂ : 1 ≤ u ^ (1/4:ℝ) := Real.one_le_rpow hu (by norm_num)
  have h₃ : Real.log (2 + L*t) ≤ scaleCost L * u ^ (1/4:ℝ) := by
    calc
      _ ≤ Real.log ((2 + L) * u) := by
        refine Real.log_le_log (by positivity) ?_
        rw [add_mul]
        exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left (le_max_right _ _) hL.le)
      _ = Real.log (2 + L) + Real.log u := Real.log_mul (by positivity) h₀.ne'
      _ ≤ Real.log (2 + L) * u ^ (1/4:ℝ) + u ^ (1/4:ℝ) / (1/4) :=
        add_le_add (le_mul_of_one_le_right h₁ h₂) (Real.log_le_rpow_div h₀.le (by norm_num))
      _ ≤ _ := by unfold scaleCost; linarith
  have h := scaleCost_one hL
  refine (Real.sqrt_le_sqrt h₃).trans ?_
  rw [Real.sqrt_mul (zero_le_one.trans h), Real.sqrt_eq_rpow (u ^ (1/4:ℝ)),
    ← Real.rpow_mul h₀.le, show (1/4:ℝ) * (1/2) = 1/8 by norm_num]
  exact mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_iff).mpr ⟨zero_le_one.trans h, le_self_pow₀ h (by decide)⟩) (by positivity)

/-- A single scale controls both the ultraviolet transfer to the
contracted leg and the soft losses at either free leg. -/
structure AtScale (k : Shell 3) (H t : ℝ) : Prop where
  one : 1 ≤ H
  pos : 0 < t
  upper : ∀ i, t * ‖k i‖ ≤ 2
  lower : ∀ i, 1 ≤ t * (H * (max 1 t) ^ (1/8:ℝ)) * ‖k i‖

theorem atScale {L : ℝ} (hL : 0 < L) (cut : ShearCut) (k : Shell 3)
    (hw : cut.weight (fun i => L⁻¹ • k i) ≠ 0) :
    ∃ t, AtScale k (scaleCost L) t := by
  obtain ⟨r, hr, hu, hd⟩ := cutoff_scale cut _ hw
  have hr₀ := (by positivity : 0 < (2:ℝ)^cut.first).trans_le hr
  let t := r / L
  have ht : 0 < t := div_pos hr₀ hL
  have hn (i : Fin 3) : ‖L⁻¹ • k i‖ = L⁻¹ * ‖k i‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  have hlog := log_product hL ht
  rw [show L*t = r from mul_div_cancel₀ _ hL.ne'] at hlog
  refine ⟨t, scaleCost_one hL, ht, fun i => ?_, fun i => ?_⟩
  · have h := hu i
    rw [hn, ← mul_assoc, ← div_eq_mul_inv] at h
    exact h
  · have h := (hd i).le
    rw [hn, show r * Real.sqrt (Real.log (2+r)) * (L⁻¹ * ‖k i‖) =
      t * Real.sqrt (Real.log (2+r)) * ‖k i‖ by unfold t; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog ht.le)
      (norm_nonneg _))

namespace AtScale

variable {k : Shell 3} {H t : ℝ} (s : AtScale k H t)

include s

theorem norm_pos (i : Fin 3) : 0 < ‖k i‖ := by
  by_contra! hn
  have hz := le_antisymm hn (norm_nonneg _)
  have h := s.lower i
  rw [hz, mul_zero] at h
  exact zero_lt_one.not_ge h

theorem transfer (i : Fin 3) : 1 + ‖k i‖ ≤ 3 * H * (1 + ‖k 0‖) := by
  have h₁ := s.one
  have hs := s.upper i
  have h₀ : 0 ≤ H * ‖k 0‖ := mul_nonneg (zero_le_one.trans h₁) (norm_nonneg _)
  rcases le_total t 1 with ht | ht
  · have h := s.lower 0
    rw [max_eq_left ht, Real.one_rpow, mul_one, mul_assoc] at h
    have hle := mul_le_mul_of_nonneg_left h (norm_nonneg (k i))
    rw [mul_one, ← mul_assoc, mul_comm ‖k i‖] at hle
    linarith only [h₀, h₁, hle.trans (mul_le_mul_of_nonneg_right hs h₀)]
  · linarith only [h₁, h₀, (le_mul_of_one_le_left (norm_nonneg (k i)) ht).trans hs]

end AtScale

end QG.Scalar.Integration.RegisteredQuiet
