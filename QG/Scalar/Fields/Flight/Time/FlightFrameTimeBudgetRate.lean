import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBudget
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRate

/-! The normalized high-frequency readings and two global bounds imply the time rate. -/

noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {q : Ξ → E} {s : Ξ → ℝ} {T S D : ℝ} {p j m : ℕ} {ρ : ℝ → ℝ}

theorem FlightFrameTimeBudget.rate (h : FlightFrameTimeBudget p j m ρ S D)
    (hs : ∀ x, S ≤ s x) (u : Ξ → ℝ → ℂ) (P : Ξ → ℝ → Space3 → ℂ) (z : ℂ)
    (hu : ∀ x, ContinuousOn (u x) (Icc 0 T))
    (hLow : ∀ f : E × ℝ → ℂ, (∀ t ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ f t) →
      (∀ a ∈ K, tsupport (fun t => f (a,t)) ⊆ Ioo 0 T) →
      ∃ C ≥ (0:ℝ), ∀ x,
        let J := fun ξ => ∫ t in (0:ℝ)..T, f (q x,t) * P x t ξ
        ((∫ t in (0:ℝ)..T, f (q x,t) * u x t) = z * ∫ ξ, J ξ) ∧
        (∀ ξ, ‖J ξ‖ ≤ C * (s x)^36 / (1+‖ξ‖)^4) ∧
        (∀ ξ, ‖J ξ‖ ≤ C * (1+‖ξ‖)^p * (ρ (s x) + ((s x)⁻¹)^(2*(j+1))))) :
    let H := {ξ : Space3 // 2 ≤ flightFrameTimeWidth ξ}
    let l := fun y : Ξ × H => flightFrameTimeWidth y.2.val
    let R := fun y : Ξ × H => ((ρ (s y.1) + ((l y)⁻¹)^m) / 2)⁻¹
    FlightFrameTimeRate K (fun y : Ξ × H => q y.1) R T 1 (fun y t =>
      ((((s y.1)^36:ℝ):ℂ) * (l y:ℂ))⁻¹ * P y.1 t y.2.val) →
    FlightFrameTimeRate K q s T j u := by
  intro H l R hHigh
  obtain ⟨hS, hD, budget⟩ := h
  refine ⟨hu, ?_⟩
  intro f hf hSupport
  obtain ⟨C, hC, low⟩ := hLow f hf hSupport
  obtain ⟨B, hB, high⟩ := hHigh.2 f hf hSupport
  let A := 1 + C + B
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hC, hB]
  have hCA : C ≤ A := by dsimp [A]; linarith only [hB]
  have hBA : B ≤ A := by dsimp [A]; linarith only [hC]
  refine ⟨‖z‖ * (A * D), by positivity, ?_⟩
  intro x
  let J (ξ : Space3) := ∫ t in (0:ℝ)..T, f (q x,t) * P x t ξ
  obtain ⟨hRead, hGlobal, hLocal⟩ := low x
  obtain ⟨hρ, sum⟩ := budget (s x) (hs x)
  have hsPos : 0 < s x := zero_lt_two.trans_le (hS.trans (hs x))
  have hGlobalA (ξ : Space3) : ‖J ξ‖ ≤ A * (s x)^36 / (1+‖ξ‖)^4 :=
    (hGlobal ξ).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCA (by positivity)) (by positivity))
  have hLocalA (ξ : Space3) :
      ‖J ξ‖ ≤ A * (1+‖ξ‖)^p * (ρ (s x) + ((s x)⁻¹)^(2*(j+1))) :=
    (hLocal ξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCA (by positivity))
      (add_nonneg hρ.1.le (by positivity)))
  have hHighA (ξ : Space3) (hξ : 2 ≤ flightFrameTimeWidth ξ) :
      ‖J ξ‖ ≤ A * (s x)^36 * flightFrameTimeWidth ξ *
        (ρ (s x) + ((flightFrameTimeWidth ξ)⁻¹)^m) := by
    let w := flightFrameTimeWidth ξ
    let scale : ℝ := (s x)^36 * w
    let error := ρ (s x) + (w⁻¹)^m
    have hw : 0 < w := zero_lt_two.trans_le hξ
    have hScale : 0 < scale := by dsimp [scale]; positivity
    have hError : 0 ≤ error := add_nonneg hρ.1.le (by positivity)
    have hBound := high (x, (⟨ξ, hξ⟩ : H))
    change ‖∫ t in (0:ℝ)..T, f (q x,t) *
      (((((s x)^36 : ℝ) : ℂ) * (w : ℂ))⁻¹ * P x t ξ)‖ ≤ B * (((error / 2)⁻¹)⁻¹)^1 at hBound
    rw [← Complex.ofReal_mul] at hBound
    change ‖∫ t in (0:ℝ)..T, f (q x,t) * ((scale : ℂ)⁻¹ * P x t ξ)‖ ≤
      B * (((error / 2)⁻¹)⁻¹)^1 at hBound
    have hComm (t : ℝ) :
        f (q x,t) * ((scale : ℂ)⁻¹ * P x t ξ) =
          (scale : ℂ)⁻¹ * (f (q x,t) * P x t ξ) := by ring
    simp only [hComm, intervalIntegral.integral_const_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hScale.le, pow_one, inv_inv, inv_mul_le_iff₀ hScale] at hBound
    change ‖J ξ‖ ≤ A * (s x)^36 * w * error
    calc
      _ ≤ scale * (B * (error / 2)) := hBound
      _ ≤ scale * (A * error) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (by linarith only [hError]) hB).trans
            (mul_le_mul_of_nonneg_right hBA hError)) hScale.le
      _ = _ := by dsimp [scale]; ring
  have hIntegral := sum hA J hGlobalA hLocalA hHighA
  change (∫ t in (0:ℝ)..T, f (q x,t) * u x t) = z * ∫ ξ, J ξ at hRead
  rw [hRead, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hIntegral (norm_nonneg z)

end QG.Scalar.Fields
