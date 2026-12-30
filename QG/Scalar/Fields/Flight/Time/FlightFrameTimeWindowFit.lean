import QG.Scalar.Fields.Flight.Time.FlightFrameTimeModes
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeWindowEntry
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeWords
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJet
import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftForm
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansion

/-! Fit left operator applications by finite sums of moving polynomial Gaussians. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Poly" => MvPolynomial Axis ℂ
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}

private theorem timeFit_inv_width (j : ℕ) (l : ℝ) (hl : 2 ≤ l) :
    ‖((l : ℂ)⁻¹)^j‖ ≤ 1 := by
  have hOne : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hNonneg := zero_le_one.trans hOne
  rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hNonneg]
  exact pow_le_one₀ (inv_nonneg.mpr hNonneg) (inv_le_one_of_one_le₀ hOne)

private theorem timeFit_of_approximation {A : E → ℝ → Op} (P : Poly)
    (h : ∀ n : ℕ, ∃ B : E → ℝ → Op, FlightFrameApproximation K n A B ∧
      FlightFrameTimeFit K (fun t l y p => B t l (flightFrameTimeCarrier l y p P))) :
    FlightFrameTimeFit K (fun t l y p => A t l (flightFrameTimeCarrier l y p P)) := by
  apply FlightFrameTimeFit.of_estimate
  intro n
  obtain ⟨B, hPrice, hFit⟩ := h n
  obtain ⟨N, C, hC, hPrice⟩ := hPrice
  obtain ⟨D, hD, hMoment⟩ := flight_frame_time_carrier_moment P N
  refine ⟨_, hFit, C * D, mul_nonneg hC (zero_le_one.trans hD), ?_⟩
  intro t ht l hl y _ p hp hp'
  have hOne : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  exact hPrice t ht hl p ((by norm_num : (1:ℝ)/2 ≤ 3/4).trans hp)
    (hp'.trans (by norm_num)) (hMoment hOne y p)

theorem FlightFrameSeparable.time_fit {F : E → Symbol} {a : Space3 → ℂ}
    (h : FlightFrameSeparable I F a) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (P : Poly) :
    FlightFrameTimeFit K (fun t l y p => flightFrameWindowOp (F t) l
      (flightFrameTimeCarrier l y p P)) := by
  intro n
  obtain ⟨C, hC, hPrice⟩ := h.time_words hI hK hKI P n
  obtain ⟨hLeadingJet, hJet⟩ := flight_frame_time_jet hI h
  let H (x : E × Space3 × Space3) := flightFrameWindowAt (F x.1) x.2
  let Z := (Complex.I • (1 : Matrix Axis Axis ℂ))
  have hOpen (x : E × Space3 × Space3) (hx : x ∈ K ×ˢ univ) :
      I ×ˢ (univ : Set (Space3 × Space3)) ∈ 𝓝 x :=
    (hI.prod isOpen_univ).mem_nhds ⟨hKI hx.1, mem_univ _⟩
  have hLeading : FlightFrameTimeModes K (fun t l y p => H (t,y,p) 0 •
      flightFrameTimeCarrier l y p P) :=
    (FlightFrameTimeModes.forward P).smooth (fun x => H x 0)
      (fun x hx => (hLeadingJet x ⟨hKI hx.1, mem_univ _⟩).contDiffAt (hOpen x hx))
  have hWords : FlightFrameTimeModes K (fun t l y p => flightFrameTimeWords n l y p P (H (t,y,p))) := by
    unfold flightFrameTimeWords
    apply FlightFrameTimeModes.sum
    intro i _
    apply FlightFrameTimeModes.sum
    intro v _
    let Q := pilotGrazingWord Z (pilotGrazingXWord v) (pilotGrazingPWord v) P
    have hTerm := (FlightFrameTimeModes.forward (K := K) Q).smooth
      (fun x => pilotGrazingJet (H x) (i+1) v)
      (fun x hx => (hJet (i+1) v x ⟨hKI hx.1, mem_univ _⟩).contDiffAt (hOpen x hx))
    have hWidth := hTerm.width (fun l => ((l : ℂ)⁻¹)^i) (timeFit_inv_width i)
    simpa only [Q, Z, Complex.ofReal_inv, smul_smul] using hWidth
  have hWidth := hWords.width (fun l => (l : ℂ)⁻¹) (fun l hl => by
    simpa only [pow_one] using timeFit_inv_width 1 l hl)
  refine ⟨_, hLeading.add hWidth, C, hC, ?_⟩
  intro t ht l hl y _ p _ _
  have hOne : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hBound := hPrice hOne t ht y p
  dsimp only at hBound
  have hPower : C * (l⁻¹)^(n+1) ≤ C * (l⁻¹)^n := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hOne)
  exact (by simpa only [H, Complex.ofReal_inv] using hBound.trans hPower)

theorem FlightFrameLeftForm.time_fit {A : E → ℝ → Op}
    (h : FlightFrameLeftForm I K A) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (P : Poly) :
    FlightFrameTimeFit K (fun t l y p => A t l (flightFrameTimeCarrier l y p P)) := by
  obtain ⟨ι, _, q, c, a, b, hq, ha, hc, hb, hA⟩ := h
  let S (j : ι) (t : E) (l : ℝ) : Op :=
    flightFramePositionOp (fun x => (q j t x : ℂ)) ∘L
      flightFrameMomentumOp (fun k => a j ((l^2)⁻¹ • k))
  have hTerm (j : ι) : FlightFrameTimeFit K (fun t l y p => S j t l (flightFrameTimeCarrier l y p P)) := by
    obtain ⟨hSep, hPrice⟩ := flight_frame_time_window_entry hI hK hKI (hq j) (ha j) (hc j)
    apply timeFit_of_approximation P
    intro n
    exact ⟨_, hPrice n, hSep.time_fit hI hK hKI P⟩
  refine (FlightFrameTimeFit.sum Finset.univ (fun j _ => (hTerm j).width (b j) (hb j))).congr ?_
  intro t ht l hl y p
  rw [hA t ht l hl]
  simp only [S, sum_apply, smul_apply]

theorem FlightFrameExpansion.time_fit {A : E → ℝ → Op} {d : ℝ}
    {U : ℕ → E → Symbol} {a : Space3 → ℂ}
    (h : FlightFrameExpansion I d A U a) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (P : Poly) :
    FlightFrameTimeFit K (fun t l y p => A t l (flightFrameTimeCarrier l y p P)) := by
  apply timeFit_of_approximation P
  intro n
  refine ⟨flightFramePolynomial U n, (h.price K hK hKI n).mono (by omega), ?_⟩
  have hTerm (j : ℕ) := ((h.sep j).time_fit hI hK hKI P).width (fun l => ((l : ℂ)⁻¹)^(2*j))
    (timeFit_inv_width (2*j))
  refine (FlightFrameTimeFit.sum (Finset.range n) (fun j _ => hTerm j)).congr ?_
  intro t _ l _ y p
  simp only [flightFramePolynomial, sum_apply, smul_apply]

end QG.Scalar.Fields
