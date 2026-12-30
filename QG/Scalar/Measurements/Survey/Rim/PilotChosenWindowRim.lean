import QG.Scalar.Measurements.Survey.Rim.PilotChosenBands
import QG.Scalar.Measurements.Survey.Rim.PilotSmoothRimArm

/-! The canonical rim window from the raw geometric site and registered flight. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources PilotSettings
open ScalarModel.Stations (gridScale probeShape)
open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- The exact time-independent quadrature, with the canonical slot of the arm. -/
def pilotChosenRimAxis (c : Constants) (i : Fin 6) (K : ℝ) (f : TT) : Amp :=
  if i = 0 then Real.sqrt (c.hbar/K) • amplitude c.hbar ((f,0),0)
  else Real.sqrt (c.hbar*K) • amplitude c.hbar (0,f,0)

/-- The duration fixed by the rim factor and the carrier. -/
def pilotChosenRimDuration (D : Design) (N : ℕ) (i : Fin 6) (K : ℝ) : ℝ :=
  D.rimX (decide (i ≠ 0)) * gridScale N / K

/-- The site inputs refer to the specified stationary quadrature and pulse.
The registered arm realizes that pulse with the exact offset and sample. -/
theorem exists_pilotChosenRimWindow (hL : 0 < L) {d D separation M : ℝ}
    {K : Fin 6 → ℝ} (B : PilotChosenBands N C d D separation K M)
    (design : Design) (i : Fin 6) (hi : i.val < 2) (disk : Fin 5) (prediction : P.box)
    (launch : Space3 × Space3) (f : TT) (y p : Space3) (start ε : ℝ)
    {h₀ : ℝ → ℝ} (shape : probeShape h₀) (train : StationRimTrain h₀)
    {satBound : ℝ} (hSat : ∀ s, |design.saturation s| ≤ satBound)
    (hOffset : ∀ j, satBound * |train.weight j| ≤ design.offset i)
    (hx : 1/C ≤ design.rimX (decide (i ≠ 0)) ∧ design.rimX (decide (i ≠ 0)) ≤ C)
    (hflat : flat (f,0) (f,0) = 1) (hTensor : tensorSite f ⊆ Metric.ball y (C/N))
    (hy : ‖y‖ < b) (hDepth : b - ‖y‖ ≤ C/N)
    (hDir : StationPlacement.direction y ∈ (P.disks disk).region)
    (hp : ‖p‖ = K i) (htan : ⟪y,p⟫_ℝ = 0)
    (hFreq : frequencyTail ε (pairedCarriers p (K i/4)) (pilotChosenRimAxis c i (K i) f))
    (hAngular : angularTail H ε (B.bands i) (pilotChosenRimAxis c i (K i) f))
    (hFits :
      let G := P.D prediction.val
      let τ := pilotChosenRimDuration design N i (K i)
      StationPlacement.fits G G.domain (Ioc 0 G.rim) (P.disks disk) (C*b/N)
        (tsupport (fun t => h₀ ((t-start)/τ)/τ)) (fun _ => tensorSite f)) :
    ∃ a : Arm w L,
      a.start = start ∧ a.stop = start + pilotChosenRimDuration design N i (K i) ∧
      Window P disk N C (K i) ε h₀ design i a prediction launch (.rim f y p) (B.bands i) ∧
      a.P = ⌊(N : ℝ)^4 * gridScale N / K i⌋₊ ∧
      stationRimOffset a train (design.offset i) ∧
      a.sample = pilotRegisterSample ∧
      (∀ j : Fin a.P, a.weights j = pilotRegisterSample ((j.val : ℝ) / a.P) /
        Real.sqrt (∑ k : Fin a.P, pilotRegisterSample ((k.val : ℝ) / a.P)^2)) ∧
      (∀ j v, Continuous (fun t => a.U j t v)) ∧
      (∀ r < a.P, a.branch r =
        ∑ j, ((a.weights j / Real.sqrt a.P : ℝ) * cis (-2*Real.pi*r*j.val/a.P)) •
          unitaryOp (a.U j (L*a.stop))) := by
  have hK := B.carrierPositive i
  obtain ⟨a, haStart, haP, hCount, hMul, hPulse, hAxis, hCut, hGenerator,
    hLiteral, hSample, hWeights, hContinuous, hBranch⟩ :=
    exists_pilotSmoothRimArm (w := w) hL B.sampleThreshold design i hi f hK start
      shape train (B.carrierUpper i) hSat hOffset
  have hτ : a.stop - a.start = pilotChosenRimDuration design N i (K i) :=
    (eq_div_iff hK.ne').mpr (by simpa [mul_comm] using hMul)
  have haStop : a.stop = start + pilotChosenRimDuration design N i (K i) := by linarith
  have hz : 0 ≤ gridScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hlower : gridScale N/(C*K i) ≤ a.stop - a.start := by
    rw [hτ, pilotChosenRimDuration, ← div_div, div_le_div_iff_of_pos_right hK]
    simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hx.1 hz
  have hupper : a.stop - a.start ≤ C*gridScale N/K i := by
    rw [hτ, pilotChosenRimDuration, div_le_div_iff_of_pos_right hK]
    exact mul_le_mul_of_nonneg_right hx.2 hz
  have hPulse' : a.h =
      fun t => h₀ ((t-start)/(pilotChosenRimDuration design N i (K i))) /
        (pilotChosenRimDuration design N i (K i)) := by
    rw [hPulse, hτ, haStart]
  refine ⟨a, haStart, haStop, ?_, hCount, hLiteral, hSample, hWeights, hContinuous, hBranch⟩
  exact ⟨haP, (B.frequencyBounds i).1, (B.frequencyBounds i).2,
    (B.bandBounds i).1, (B.bandBounds i).2, hi, hCut, hlower, hupper, hPulse, hMul,
    hGenerator, hflat, hTensor, hy, hDepth, hDir, hp, htan, hAxis,
    (show a.axis a.start = pilotChosenRimAxis c i (K i) f from hAxis a.start).symm ▸ hFreq,
    (show a.axis a.start = pilotChosenRimAxis c i (K i) f from hAxis a.start).symm ▸ hAngular,
    hPulse'.symm ▸ hFits⟩

end QG.Scalar.Measurements.Stations
