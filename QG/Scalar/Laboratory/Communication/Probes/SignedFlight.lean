import QG.Scalar.Laboratory.Communication.Controllers.FrameError
import QG.Scalar.Laboratory.Communication.Controllers.InterpolatePrice

/-! Pay both signs of a physical flight using the uncompressed
low sections and the preplaced lists at each intermediate date. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

def ColumnComparison (U : Canonical.Timing.StockBand A j ε) (a : ℝ)
    (v : ℕ → x.H.E) (u : ℕ → Forty → x.H.E) (E : ℝ≥0∞) : Prop :=
  ∀ b, (∀ i, highColumn U.labels (u i) (b i)) → signedError U a v b ≤ E

def flightPrice (U : Canonical.Timing.StockBand A j ε) (h : ℝ) (E R : ℝ≥0∞) : ℝ≥0∞ :=
  4 * (E + ENNReal.ofReal ((|h| * Real.exp (-physicalS j))^2) +
    ENNReal.ofReal ((|h / physicalS j| * ‖U.d‖)^2) * R +
    ENNReal.ofReal ((|h / physicalS j| * ‖U.kernel‖)^2) *
      ENNReal.ofReal ((physicalS j)^(-4 : ℤ)))

variable (U : Canonical.Timing.StockBand A j ε)

/-- The comparison includes the incoming and outgoing clock phases,
the generator fit on the whole image, the norm omitted by the
multiplier, and the independently prescribed finite-fibre error. -/
theorem signed_flight (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hj : 2 ≤ j)
    {v : ℕ → x.H.E} {u : ℕ → Forty → x.H.E} {t h : ℝ} {E R : ℝ≥0∞}
    (hStart : ColumnComparison U t v u E)
    (hFrame : ∀ s ∈ Icc (0:ℝ) 1, FrameEstimate U.labels U.P (flight U u (h*s)) R) :
    ColumnComparison U (t+h) (fun i => x.wait (c.length*h) (v i))
      (flight U u h) (flightPrice U h E R) := by
  have h₀ := hFrame 0 (left_mem_Icc.mpr zero_le_one)
  rw [mul_zero, flight_zero] at h₀
  choose b r hb hr hHigh hd hRes using fun i =>
    synthesisPath_of_lowWait U hB hj (kernel_eq U hB hj) (u i) (h₀.finite i) h
  let B (s : ℝ) (i : ℕ) := b i s
  have hSynth (s : ℝ) (i : ℕ) : highColumn U.labels (flight U u (h*s) i) (B s i) := hHigh i s
  have hInitial := hSynth 0
  rw [mul_zero, flight_zero] at hInitial
  have hMass := (projected_mass U hj hInitial).trans h₀.mass
  have hIntegrated (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      (∑' i, ENNReal.ofReal (‖r i s‖^2)) ≤
        ENNReal.ofReal ((|h / physicalS j| * ‖U.d‖)^2) * R := by
    refine le_trans ?_ (mul_le_mul' le_rfl ((hFrame s hs).exit (B s) (hSynth s)))
    rw [multiplierLoss, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [sectionMass_flight U hB (h₀.finite i), sectionMass_eq (h₀.finite i),
      ← ENNReal.ofReal_sub _ (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hRes i s)
  have he := signedWait_error_sum U t h v (b := B) (r := fun s i => r i s)
    (fun i => (hb i).continuousOn) (fun i => (hr i).continuousOn) (fun i s _ => hd i s)
    (hStart (B 0) hInitial) hMass hIntegrated
    (fun s hs => (hFrame s hs).miss (B s) (hSynth s))
  intro z hz
  have hEnd := hSynth 1
  rw [mul_one] at hEnd
  rw [show z = B 1 from funext fun i => highColumn_eq (hz i) (hEnd i)]
  rw [mul_one] at he
  exact he

end QG.Scalar.Measurements.Laboratory
