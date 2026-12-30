import QG.Scalar.Fields.Flight.Instruments.FlightPilotTensor
import QG.Scalar.Fields.Flight.Instruments.FlightReturnedLine
import QG.Scalar.Fields.Flight.Instruments.FlightLines
import QG.Scalar.Measurements.Stations.Optics.SeedPrior

/-! The supported physical pilot Weyl lines have exactly zero fitted phase. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {K : Set Amp}

/-- Use the same line parameter inside the Stone group of the
physical axis and that of its ordinary return. -/
theorem FlightLines.tensor (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    (t : ℝ) {V : Set x.H.E} (hV : IsCompact V) :
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
      ∀ θ ∈ Metric.closedBall p B.r, ∀ s ∈ Icc (-τ) τ,
      ∀ f ∈ K, TensorOnly f → ∀ v ∈ V,
        let W := (QG.Scalar.Laboratory.faceFlight w (B.z θ) l s).pull (unitaryOp (w.W (t • dilate l f)))
        let R := unitaryOp (x.F.D (t • (S [(B.z θ,s)]).inverse f))
        ‖W v - R v‖ ≤ ε ∧ ‖W.adjoint v - R.adjoint v‖ ≤ ε := by
  intro ε hε
  filter_upwards [h.2 t V hV ε hε] with l hl θ hθ s hs f hf ht v hv'
  have he := hl (⟨θ,hθ⟩,⟨s,hs⟩) f hf (flight_tensor_mean ht) v hv'
  obtain ⟨hw,hx⟩ := flight_inverse_line w (S [(B.z θ,s)]) l (hv f hf) t
  dsimp only at he
  rw [hw,hx] at he
  exact he

/-- The prior, arm and true mark are literal. One threshold applies
to all settings whose active axes lie in the tested compact set. -/
theorem flight_pilot_lines (h : FlightLines w S B K) (hv : ∀ f ∈ K, Amplitude f)
    (hτ : 0 < τ) {C : ℝ} {H : Harmonics}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (t : ℝ) {V : Set x.H.E} (hV : IsCompact V) :
    let P := B.prior hτ A I hI
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ {N : ℕ} {C₀ : ℝ} (T : PilotPlan w P N l C₀)
      (β : P.box) (i : Fin 6) (r : Record), ∀ s ∈ tsupport (T.arms i r).h,
      (T.arms i r).axis s ∈ K → ∀ v ∈ V,
        let W := (QG.Scalar.Laboratory.faceFlight w (P.z β.val) l s).pull
          (unitaryOp (w.W (t • dilate l ((T.arms i r).axis s))))
        let R := unitaryOp (x.F.D (t • returnedAxis S P (T.arms i r) β.val s))
        ‖W v - R v‖ ≤ ε ∧ ‖W.adjoint v - R.adjoint v‖ ≤ ε := by
  intro P ε hε
  filter_upwards [h.tensor hv t hV ε hε] with l hl N C₀ T β i r s hs hm
  have ht := (T.arms i r).valid.2.1 hs
  have hDate := T.limits.2.2 i r
  have hPos := T.limits.1.trans (hDate.1.trans ht.1)
  have hEnd : s < τ/2 := (ht.2.trans hDate.2.1).trans_lt T.limits.2.1
  exact hl β.val β.property s ⟨(neg_nonpos.mpr hτ.le).trans hPos,
    (hEnd.trans (half_lt_self hτ)).le⟩ _ hm
    (Eventually.of_forall ((flight_pilot_tensor T i r).1 s hs))

end QG.Scalar.Fields
