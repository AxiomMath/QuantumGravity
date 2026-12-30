import QG.Scalar.Fields.Flight.Instruments.FlightCompareRun
import QG.Scalar.Fields.Flight.Instruments.FlightDataRun
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct
import QG.Scalar.Measurements.Stations.Writing.StationOrdinaryCommand

/-! Prefix comparison for the summed data drive on ordinary reached columns. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.ScalarModel.Stations (envelope)
open QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Each enabled pulse contributes its reached matrix error multiplied by its
profile. The common scalar offset cancels before summing these errors. -/
theorem flight_data_compare {c : Constants} {x : Realized c} (w : Field x) (z : Label)
    (lab : Apparatus x) {K Y : Hilbert} (J : Split lab.H K Y)
    {l a b σ : ℝ} (hl : 0 < l) (hab : a ≤ b)
    {ι : Type} [Fintype ι] {h : ℝ → ℝ} (hp : pulse h σ)
    (t : ι → ℝ) (V : ι → Op lab.H) (enabled : ι → Prop) (U : ℝ → Unitary lab.H lab.H)
    (he : Evolved lab (fun s => ∑ i, if enabled i then
      envelope c l (t i) σ h (1 + V i) s else 0) (l*a) (l*b) U)
    (R : ι → ℝ → Unitary lab.H lab.H) (W : ℝ → Unitary Y Y)
    (hw : StationSolution (fun s => ∑ i, J.left.pull
      (stationOrdinaryCommand lab l a (t i) h (V i) (R i) (enabled i) s)) a W)
    {B ε : ℝ} (hB : ∀ s, |h s| ≤ B) (hε : 0 ≤ ε) (v : Y.E)
    (hDiff : ∀ s ∈ Ioo a b, ∀ i, enabled i → h (s-t i) ≠ 0 →
      let X := J.left.pull (pullOp (stationCopyBattery lab l a s) (pullOp (R i s) (V i)))
      let Z := flightDrivenCut w (lab := lab) J z (V i) l a s
      ‖Z (W s v) - X (W s v)‖ ≤ ε) :
    ∀ s ∈ Icc a b, ‖flightDataRun w z lab J l a U s v - W s v‖ ≤
      (Fintype.card ι : ℝ) * (B * ε) * (s-a) := by
  let X (i : ι) (s : ℝ) :=
    J.left.pull (pullOp (stationCopyBattery lab l a s) (pullOp (R i s) (V i)))
  let Z (i : ι) (s : ℝ) := flightDrivenCut w (lab := lab) J z (V i) l a s
  let k (i : ι) (s : ℝ) := -Complex.I * (h (s-t i) : ℂ)
  let g (i : ι) (s : ℝ) : Op Y := if enabled i then k i s • (1 + Z i s) else 0
  let f (i : ι) (s : ℝ) : Op Y :=
    J.left.pull (stationOrdinaryCommand lab l a (t i) h (V i) (R i) (enabled i) s)
  obtain ⟨hStart, hCont, hDeriv⟩ := flight_data_run w z lab J hl hab hp t V enabled U he
  have hOrdinary (u : Y.E) : Continuous (fun s => W s u) :=
    continuous_iff_continuousAt.mpr fun s => (hw.2 s u).continuousAt
  have hB₀ : 0 ≤ B := (abs_nonneg (h 0)).trans (hB 0)
  have hTerm (s : ℝ) (hs : s ∈ Ioo a b) (i : ι) :
      ‖g i s (W s v) - f i s (W s v)‖ ≤ B * ε := by
    by_cases hi : enabled i
    · have hResidual : g i s (W s v) - f i s (W s v) =
          k i s • (Z i s (W s v) - X i s (W s v)) := by
        simp only [g, f, k, X, stationOrdinaryCommand, ite_eq_left hi, map_smul, map_add,
          J.left.total, smul_apply, add_apply, ← smul_sub, add_sub_add_left_eq_sub]
      rw [hResidual]
      by_cases hh : h (s-t i) = 0
      · simpa only [k, hh, Complex.ofReal_zero, mul_zero, zero_smul, norm_zero] using
          mul_nonneg hB₀ hε
      · have hPulse : ‖k i s‖ ≤ B := by
          simpa [k, Real.norm_eq_abs] using hB (s-t i)
        rw [norm_smul]
        exact mul_le_mul hPulse (hDiff s hs i hi hh) (norm_nonneg _) hB₀
    · simpa only [g, f, stationOrdinaryCommand, ite_eq_right hi, map_zero, zero_apply, sub_zero,
        norm_zero] using mul_nonneg hB₀ hε
  refine flight_compare_run (flightDataRun w z lab J l a U) W
    (fun s => ∑ i, g i s) (fun s => ∑ i, f i s) hab hStart hw.1 hCont
    (fun u => (hOrdinary u).continuousOn) hDeriv (fun s _ => hw.2 s) v ?_
  intro s hs
  simp only [sum_apply, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖g i s (W s v) - f i s (W s v)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, B * ε := Finset.sum_le_sum fun i _ => hTerm s hs i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QG.Scalar.Fields
