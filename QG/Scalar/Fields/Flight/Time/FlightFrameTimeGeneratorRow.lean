import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowGenerator

noncomputable section

open Filter Set MeasureTheory
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open private grazingIntegrated_temperate from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "Phase" => Space3 × Space3
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Slots" => Component → FourierLp
local notation "Env" => 𝓢(Space3, ℂ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {F : E → Symbol} {a : Space3 → ℂ} {N : ℕ}
    {G : Component → Component → Fin (N+1) → E → Symbol}

theorem flight_frame_time_generator_row (hI : IsOpen I)
    (hF : FlightFrameSeparable I F a) (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0)
    {t : E} (ht : t ∈ I) {l d : ℝ} (hl : 1 ≤ l) (hd : 0 < d)
    {T : ℕ → ℝ} (hT : ∀ i, 0 ≤ T i) {S : ℕ × ℕ → ℝ} (hS : ∀ i, 0 ≤ S i)
    {k : ℕ} {y p : Space3} {g : ℕ → Component → Env} {f : Component → Env}
    (hg : ∀ i ≤ k, ∀ a j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j)
    (hf : ∀ a z, faceFlatComplexFourier (f a) z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
          faceFlatComplexFourier (g i a) (l⁻¹ • (z-l^2 • p))) :
    let D := flightFrameWindowAt (F t) (y,p)
    let H := fun i j => flightFrameWindowSeries l (fun r => G i j r t) (y,p)
    PilotGrazingSymbolBounds l d k 2 0 T D →
    (∀ i j, PilotGrazingSymbolBounds l d k 0 0 T (H i j)) →
    ∃ w : Component → Env, (∀ a z, w a z =
      ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (z-y) *
        ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
          pilotGrazingEnvelopeAction l D H (g i) a (l • (z-y))) ∧
      (fun i => (faceFlatComplexFourier (w i)).toLp 2 volume) =
        flightFrameGeneratorOp l (F t) (fun i j r => G i j r t)
          (fun i => (faceFlatComplexFourier (f i)).toLp 2 volume) := by
  intro D H hD hH
  choose w hw using pilotGrazingGeneratorRow hl hd k 0 T hT S hS y p D H hD hH g f hg hf
  have hDGrowth := grazingIntegrated_temperate hl hT D hD
  have hHGrowth (i j : Component) := grazingIntegrated_temperate hl hT (H i j) (hH i j)
  refine ⟨w, ?_, ?_⟩
  · intro i z
    exact (hw i z).trans
      (pilotGrazingSymbolAction (zero_lt_one.trans_le hl) y p D H hDGrowth hHGrowth k g f hf i z)
  · funext i
    let A := flightFrameWindowOp (F t) l
    let B (i j : Component) := flightFrameWindowSeriesOp l (fun r => G i j r t)
    let R (j : Component) (z : Phase) := l^2 • (if i = j then D z else 0) + H i j z
    let P (j : Component) := (if i = j then (l:ℂ)^2 • A else 0) + B i j
    have hA := hF.window_at hI ht l y p
    have hB (i j : Component) := flight_frame_window_series_action (hG i j) hI ht l y p
    have hR (j : Component) : (R j).HasTemperateGrowth := by
      by_cases hij : i = j
      · simp only [R, ite_eq_left hij]
        exact ((Function.HasTemperateGrowth.const (l^2)).smul hDGrowth).add (hHGrowth i j)
      · simpa only [R, ite_eq_right hij, smul_zero, zero_add] using hHGrowth i j
    have hP (j : Component) : FlightFrameLeftAction (fun x k => R j (x-y,(l^2)⁻¹ • k-p)) (P j) := by
      by_cases hij : i = j
      · simp only [P, R, ite_eq_left hij, Complex.real_smul, Complex.ofReal_pow]
        exact (hA.scale ((l:ℂ)^2)).add (hB i j)
      · simpa only [P, R, ite_eq_right hij, smul_zero, zero_add] using hB i j
    let u : Slots := fun j => (faceFlatComplexFourier (f j)).toLp 2 volume
    change (faceFlatComplexFourier (w i)).toLp 2 volume =
      (l:ℂ)^2 • A (u i) + ∑ j, B i j (u j)
    rw [flight_frame_row_action (l := l) (y := y) (p := p) (R := R) (A := P) (hw i) hR hP]
    simp only [P, add_apply, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, smul_apply]
    · intro j _ hj
      rw [ite_eq_right hj.symm, zero_apply]
    · simp

end QG.Scalar.Fields
