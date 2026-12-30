import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentRecoveryLive

/-! Occupied recovery on the actual incident chart, from transfer and
live-label mass estimates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.IncidentCalibration
open QG.ScalarModel.BH (Barrier Radius Letters ordinary)

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

/-- Compare the actual return chart, after the full release isometry, to
the actual working output. -/
def incidentReapplicationError {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (hR : 0 < R) (v : x.H.E) : ℝ :=
  let P := a.released.placement R
  let stopped := f.stopped.symm v
  let returned := T.decode R t v
  let out := (P.output.square (P.working stopped)).toLp (P.output.read (P.working stopped))
  let U := a.released.whole R hR t true
  ‖U (C.pre returned) - out‖

/-- The transfer estimate supplies the working-cut defect and the spectral
live-mass deficit supplies the nonlive defect, on the same occupied chart. -/
theorem onOccupation_of_transfer_and_live_mass (I : OnInputs a)
    (A : QG.Canonical.BH.Occupation B) (b : Radius) (hCal : a.released.calibrated b.b)
    (hTransfers : ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        let v := (A.cols i R h).atTime t u
        a.released.transfers R (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) t v m ∧
          (t ≤ 120*R^3 → ‖ordinary x v - f.stopped.symm v‖ ≤ (R^m)⁻¹))
    (hMass : ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        let v := (A.cols i R h).atTime t u
        ‖v‖^2 - (B.Y.μ t v).real incidentLiveSet ≤ (R^m)⁻¹)
    (hReapply : ∀ i (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ᶠ R in atTop, ∀ h : A.first ≤ R,
      ∀ t ∈ Icc (QG.Canonical.BH.startTime B R)
        (max 120 (QG.Canonical.BH.sourceEnd B.pair i - δ)*R^3),
      ∀ u : Letters.E, ‖u‖ ≤ 1 →
        incidentReapplicationError (I.chart R t) (lt_of_lt_of_le (zero_lt_one.trans A.floor) h)
          ((A.cols i R h).atTime t u) ≤ (R^m)⁻¹) :
    a.onOccupation A b := by
  refine ⟨⟨I, ?_⟩, hCal, hTransfers⟩
  intro i m δ hδ
  filter_upwards [eventually_ge_atTop (4 : ℝ), hTransfers i (2*(m+1)) δ hδ,
    hMass i (2*(m+1)) δ hδ, hReapply i (m+1) δ hδ] with R hR hT hM hC
  intro h t ht u hu
  exact returnChart_recovers_of_transfer_and_live_mass (I.chart R t)
    (lt_of_lt_of_le (zero_lt_one.trans A.floor) h) hR _ m
    (hT h t ht u hu).1 (hM h t ht u hu) (hC h t ht u hu)

end QG.Scalar.Barriers
