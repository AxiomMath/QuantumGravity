import QG.Scalar.Fields.Flight.Instruments.FlightImageCompact
import QG.Scalar.Fields.Flight.Instruments.FlightOverlapControl
import QG.Scalar.Fields.Flight.Instruments.FlightSeedSequence
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Compactness on the full prior follows already from the vacuum flight. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- No regularity of the fitted character is needed for compactness of
the returned axes in the amplitude norm. -/
theorem flight_seed_image {c : Constants} {x : Realized c} (w : Field x)
    (S : History → Tangent) {L₀ : Sectors x.H} (hF : x.F = L₀.fock c.hbar)
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {p : Param}
    (B : SeedBox e hχ b τ p) {K : Set Amp} (hK : IsCompact (ampLp '' K))
    (hValid : ∀ f ∈ K, Amplitude f) :
    let α := ↥(Metric.closedBall p B.r) × ↥(Icc (-τ) τ)
    let A := fun (i : α) => (S [(B.z i.1.val,i.2.val)]).inverse
    (∀ ε > (0:ℝ), ∃ l > (0:ℝ), ∀ i : α, ∀ f ∈ K, ∃ r : ℝ,
      let U := (QG.Scalar.Laboratory.faceFlight w (B.z i.1.val) l i.2.val).pull (unitaryOp (w.W (dilate l f)))
      ‖cis r • U L₀.vac - x.F.D (A i f) L₀.vac‖ ≤ ε) →
    IsCompact (ampLp '' {a : Amp | ∃ i f, f ∈ K ∧ a = A i f}) := by
  intro α A hFit
  let _ : CompactSpace ↥(Metric.closedBall p B.r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace ↥(Icc (-τ) τ) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hv (i : α) (f : Amp) (hf : f ∈ K) : Amplitude (A i f) :=
    mapValid (S _).continuous.2 (hValid f hf)
  apply flight_image_compact hK A
  intro i j hi f g hf hg hfg
  apply flight_overlap_control L₀ (fun n => hv (i n) _ (hf n)) (hv j _ hg)
  intro ε hε
  obtain ⟨l,hl,h⟩ := hFit ε hε
  have hθ : Tendsto (fun n => (i n).1) atTop (𝓝 j.1) :=
    (continuous_fst.tendsto j).comp hi
  have ht : Tendsto (fun n => (i n).2.val) atTop (𝓝 j.2.val) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_snd.tendsto j).comp hi)
  have hc := flight_seed_sequence w B hl hθ ht (fun n => hValid _ (hf n)) (hValid _ hg) hfg L₀.vac
  simp only [hF] at h
  exact ⟨_,_,hc,h j g hg,fun n => h (i n) (f n) (hf n)⟩

end QG.Scalar.Fields
