import QG.Scalar.Laboratory.Communication.Probes.SignedLists

/-! Before applying the two common smoothing factors, at most one
ordinary derivative leg can escape the bounded Wick support. It is then
controlled by the total signed momentum. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

def radialTail (k : Space3) : ℝ := 1 / (1 + ‖k‖)^4

def logTail (k : Space3) : ℝ := (1 + Real.log (2 + 2 / ‖k‖)) * radialTail k

def weightedTail (k : Space3) : ℝ := shellMajorant 0 k + radialTail k

theorem radialTail_pos (k : Space3) : 0 < radialTail k := by
  unfold radialTail
  positivity

theorem radialTail_le_one (k : Space3) : radialTail k ≤ 1 :=
  (div_le_one (by positivity : 0 < (1 + ‖k‖)^4)).mpr
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg k)))

theorem logTail_ge (k : Space3) : radialTail k ≤ logTail k := by
  apply le_mul_of_one_le_left (radialTail_pos k).le
  exact le_add_of_nonneg_right (Real.log_nonneg
    (by linarith [show 0 ≤ 2 / ‖k‖ by positivity]))

theorem logTail_pos (k : Space3) : 0 < logTail k :=
  (radialTail_pos k).trans_le (logTail_ge k)

theorem weightedTail_pos (k : Space3) : 0 < weightedTail k :=
  add_pos_of_nonneg_of_pos (shellMajorant_nonneg 0 k) (radialTail_pos k)

theorem edge_le {k : Space3} (hk : ‖k‖ ≤ 2) :
    1 + Real.log (2 + 2 / ‖k‖) ≤ 81 * logTail k := by
  have h : (1 + ‖k‖)^4 ≤ (3:ℝ)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₁ : 1 ≤ 81 * radialTail k := by
    rw [radialTail, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    linarith
  have hp : 0 ≤ 1 + Real.log (2 + 2 / ‖k‖) := by
    have hl : 1 ≤ 2 + 2 / ‖k‖ := by linarith [show 0 ≤ 2 / ‖k‖ by positivity]
    linarith [Real.log_nonneg hl]
  unfold logTail
  rw [mul_left_comm]
  exact le_mul_of_one_le_right hp h₁

/-- A single test in ordinary physical momentum coordinates. The weight
of the total momentum will be paid by the Schwartz centre factor. -/
structure ListControl (a : Fin m → Bool) (F : ℕ → Shell m → ℂ) : Prop where
  measurable : ∀ n, Measurable (F n)
  limit : ∃ L : Shell m → ℂ, ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (L q))
  estimate : ∃ C ≥ (0 : ℝ), ∀ n q, ‖F n q‖ ≤
    C * (1 + ‖signedVector a q‖)^5 * ∏ i, logTail (q i)

end QG.Scalar.Measurements.Laboratory
