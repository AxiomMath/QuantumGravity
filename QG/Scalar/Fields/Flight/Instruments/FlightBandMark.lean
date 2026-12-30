import QG.Scalar.Fields.Flight.Instruments.FlightVaryCompact
import QG.Scalar.Fields.Flight.Instruments.FlightDirectImage
import QG.Scalar.Fields.Flight.Instruments.FlightMarkMatrix
import QG.Scalar.Fields.Flight.Instruments.FlightBandCompact
import QG.Scalar.Measurements.Stations.Recovery.StationBandMark

/-! The fitted marked decoder. The ordinary factors used at the far end
identify the original list, independent of the date of measurement.
The threshold is uniform on the full ball of logical observables. -/

noncomputable section

open Filter Set Metric
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Boson Recognition Witness
open Canonical.Null Canonical.Stations Canonical.StationFlags Canonical.StationRows
open QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ cap C : ℝ} {p : Param} {B : SeedBox e hχ b τ p}
    (A : StationProbeBox B cap) {hτ : 0 < τ} (hc : cap ≤ stationSphericalCap e hτ)
    (fit : StationFittedMarks w S B hτ)
    (lines : ∀ K : Set Amp, IsCompact (ampLp '' K) → (∀ f ∈ K, Amplitude f) → FlightLines w S B K)
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)

variable {N : ℕ} {k : Scale N} {G M M₀ : ℝ} (U : Slots (B.prior hτ V I hI) k)
    (hS : StationAngularTransport S (B.prior hτ V I hI) M)
    (hAxes : ∀ θ : (B.prior hτ V I hI).box, ScalarModel.Stations.boundedAxes k b G
      (fun i j => (V θ.val θ.property).f (U.sample θ i j)))
    (hVary : StationVaryArray S (B.prior hτ V I hI) N M₀
      (fun θ i j => (V θ.val θ.property).f (U.sample θ i j)))

include A hc fit lines hV hx hS hAxes hVary in
theorem flight_band_mark {C₅ : Encoder} (E : Code k C₅) (hC : FiveCode C₅)
    {I₀ Y : Hilbert} (Q : Split x.H I₀ Y) (D : Mask) (hD : D.card = 3)
    (R : StationBandRead C₅ k D) {Z : Set Y.E} (hZ : IsCompact Z) :
    let P := (B.prior hτ V I hI)
    let f := fun (θ : P.box) (j : AxisIndex k.Ports) =>
      (V θ.val θ.property).f (U.sample θ j.1 j.2)
    ∃ Z' : Set Y.E, IsCompact Z' ∧ ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
      ∀ (θ : P.box) (t : ℝ), t ∈ Icc 0 P.time →
      ∀ L : Canonical.MarkRead.Frame w k l (fun i s => held S P θ l t (U.sample θ i s))
          (atMarkDisk (w := w) (S := S) (θ := θ) (L := l) t),
      ∀ {C₀ : ℝ} (W : Writer w S P U E θ l C₀),
        ∃ (read : Canonical.MarkRead.Read L W.lab E D (markAlgebra W t D))
          (H : SurvivorMarkFactors L W.lab D) (J : Unitary x.H x.H),
          (∀ j (s : ℝ) v, w.W (s • axis L.osc j) (J v) = J (x.F.D (s • f θ j) v)) ∧
          ∀ X : Op (Logical k), ‖X‖ ≤ 1 →
            let X₀ := H.field.split.left.pull (R.split.left.pull X)
            let X₁ := Q.left.pull (pullOp J X₀)
            read.checked.inner.pull X = W.lab.split.left.pull X₀ ∧
              ∀ v ∈ Z, X₁ v ∈ Z' ∧
                ‖Q.left.pull ((QG.Scalar.Laboratory.faceFlight w (P.z θ.val) l t).pull X₀) v - X₁ v‖ ≤ ε := by
  intro P f
  have hF : x.F = F.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hf (θ : P.box) (i : k.Ports) (j : Bool) : Amplitude (f θ (i,j)) :=
    ((V θ.val θ.property).norm _ (U.shape θ i j).1.1).1
  obtain ⟨D₀,hD₀,hd₀,hInit⟩ := flight_vary_compact fit hF V I hI _ hVary hf
  obtain ⟨K,hK,hValid,hActive⟩ := flight_direct_image fit hF V I hI hD₀ hd₀ hS
  obtain ⟨Z',hZ',hAll⟩ := flight_mark_matrix (lines K hK hValid) hValid a F basis hx
    (survivorMarkIndex k D) (flight_band_compact R) Q hZ
  refine ⟨Z',hZ',?_⟩
  intro ε hε
  filter_upwards [hAll ε hε,eventually_gt_atTop (0:ℝ)] with l hl hpos θ t ht L C₀ W
  have hDate : t ∈ Icc (-τ) τ := ⟨(neg_nonpos.mpr hτ.le).trans ht.1,
    ht.2.trans (show τ/2 ≤ τ by linarith only [hτ])⟩
  have hHeld (j : AxisIndex k.Ports) :
      let y := (S [(B.z θ.val,t)]).direct (f θ j)
      y ∈ K ∧ FlightZeroMean y := by
    refine ⟨hActive θ t ht _ (hInit θ j.1 j.2),?_⟩
    intro u hu h
    exact flight_odd_pair A hτ hc θ.property _ (hV θ.val θ.property)
      (hS θ t ht).2.1 hu h (F := U.sample θ j.1 j.2)
      (U.shape θ j.1 j.2).1.1 (U.shape θ j.1 j.2).2
  have hAxes' (j : AxisIndex k.Ports) :
      axis L.osc j = dilate l ((S [(B.z θ.val,t)]).direct (f θ j)) := by
    obtain ⟨i,s⟩ := j
    cases s
    · exact (L.ideal i).1
    · exact (L.ideal i).2
  obtain ⟨J,hJ⟩ := flight_mark_return a F basis hx L.osc (f θ) (hAxes θ).1
  obtain ⟨read,H,hRead⟩ := stationBandMark L W.lab E hC D hD R
  refine ⟨read,H,J,hJ,?_⟩
  intro X hX X₀ X₁
  refine ⟨?_,hl θ.val θ.property t hDate (f θ) (hAxes θ).1 hHeld L.osc hAxes' J hJ
    H.field _ (mem_image_of_mem _ hX)⟩
  rw [hRead,stationBandMark_field,flight_mark_displacement hpos]

end QG.Scalar.Fields
