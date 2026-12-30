import QG.Scalar.Measurements.Stations.StationCubicSpace
import QG.Scalar.Measurements.Stations.Writing.StationFlagPrefix

/-! Package the station installation and its cubic space bounds. -/

noncomputable section

open Module
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (boundedAxes)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {S : History → Tangent}
  {N : ℕ} {k : Scale N} {C₅ : Encoder} {E : Code k C₅} {L C : ℝ}

/-- Keep the supplied installation data and certify the flags, finite
supports and decoder workspace uniformly over the prior. -/
def stationInstallation (A : Slots P k) (hrow : (A.layout.rows:ℝ) ≤ C*N)
    (axes : ∀ β, boundedAxes k b C fun i s => (P.right β.val β.property).f (A.sample β i s))
    (write : ∀ β, Writer w S P A E β L C)
    (pilot : Fin 5 → PilotPlan w P N L C)
    (plate : ∀ d, (pilot d).disk = d) (dataBand : StationSources.Annulus)
    (dataDegrees : N/C ≤ (dataBand.low:ℝ) ∧ (dataBand.high:ℝ) ≤ C*N)
    (pilotApart : ∀ d i, Disjoint dataBand.band ((pilot d).bands i).band)
    (dataTail : ∀ β i, let W := write β
                       let G := (S [(P.z β.val,2*W.σ)]).inverse
                       StationSources.angularTail H W.approximationError dataBand (G (dilate L⁻¹ (W.T.q i))) ∧
                       StationSources.angularTail H W.approximationError dataBand (G (dilate L⁻¹ (W.T.p i))))
    (get : ∀ d, Reader w S A (pilot d))
    (batteryCalibration : ∀ d M r, r ∈ (pilot d).records → ∀ i,
      rowEnabled (pilot d) (get d).date (get d).allow M r i →
      predictedBattery (get d) (write ((pilot d).estimate r)) M r i)
    (decode : ∀ d, TripleDecoders (get d) E)
    (hIdle : ∀ β, finrank ℂ (write β).flagIncoming.idle.E = 1)
    (hReader : ∀ d, finrank ℂ (get d).flagIncoming.idle.E = 1)
    (hN : 9 ≤ N) (hC : 1 ≤ C)
    (hW : log2 (stationWriterCard k C) ≤ C*(N:ℝ)^3)
    (hR : ∀ d, log2 (stationReceiverCard A (pilot d)) + log2 (Fintype.card k.Data) ≤ C*(N:ℝ)^3) :
    Installation w S P k E L C := by
  let spaces (d : Fin 5) := station_spaces (get d) write hIdle (hReader d) hN hC hW (hR d)
  refine {
    ports := A
    rowBound := hrow
    axes := axes
    write := write
    pilot := pilot
    plate := plate
    dataBand := dataBand
    dataDegrees := dataDegrees
    pilotApart := pilotApart
    dataTail := dataTail
    get := get
    batteryCalibration := batteryCalibration
    decode := decode
    writerFlagPrefixes := fun β => stationWriterFlagPrefixes (write β)
    receiverFlagPrefixes := fun d β M r hr _ ht => stationReceiverFlagPrefixes (get d) (write β) M r hr ht
    writerSpace := (spaces 0).1
    phaseSpace := fun d => (spaces d).2.1
    receiverSpace := ?_
    workspace := fun d M Q hd hs hc => (spaces d).2.2.2.1 M Q (decode d M Q hd hs hc) hd
  }
  intro d
  obtain ⟨n, hbits, hn, V, hRead⟩ := (spaces d).2.2.1
  have hData : 0 ≤ log2 (Fintype.card k.Data) := by
    rw [stationData_bits]
    exact Nat.cast_nonneg _
  exact ⟨n, (le_add_of_nonneg_right hData).trans hbits, hn, V, hRead⟩

/-- The installed prefix bounds control the terminal instrument; the
standard pilot budget provides the public record count. -/
theorem stationInstallation_cost (U : Installation w S P k E L C) (hN : 9 ≤ N) (hC : 1 ≤ C) :
    ∀ β d, instrumentCost (U.get d) (U.write β) := by
  exact stationInstallation_instrumentCost U
    (fun d => (pilot_spaces (U.pilot d) hN hC).1)

end QG.Scalar.Measurements.Stations
