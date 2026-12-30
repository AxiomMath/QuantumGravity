import QG.Scalar.Measurements.Stations.StationInstallationSpace
import QG.Scalar.Measurements.Stations.StationCorrectedEnergyRanks
import QG.Scalar.Measurements.Stations.StationCubicSpace
import QG.Scalar.Measurements.Stations.Recovery.StationBandDecoder
import QG.Scalar.Measurements.Stations.StationLaunchTrial

/-! Assemble the installed launch tables with one decoder family per disk. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationSources
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {χ : Test} {b : ℝ} {H : Harmonics}

private theorem launchBoundedAxes_mono {N : ℕ} {k : Scale N} {G C : ℝ}
    {f : k.Ports → Bool → Amp} (hG : 0 < G) (hGC : G ≤ C)
    (h : ScalarModel.Stations.boundedAxes k b G f) : ScalarModel.Stations.boundedAxes k b C f := by
  refine ⟨h.1,fun a => ?_⟩
  dsimp only
  obtain ⟨hAmp,hLower,hUpper,hGraph⟩ := h.2 a
  have hCoeff : 0 ≤ (∑ i, ∑ s, (a i s)^2) := by positivity
  have hRate : 0 ≤ (N:ℝ)*(∑ i, ∑ s, (a i s)^2) := by positivity
  refine ⟨hAmp,(div_le_div_of_nonneg_left hRate hG hGC).trans hLower,
    hUpper.trans ?_,fun j hj => ⟨(hGraph j hj).1,(hGraph j hj).2.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGC (Nat.cast_nonneg _)) hCoeff
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGC (by positivity))
      (Real.sqrt_nonneg _)

/-- The cubic space budget and a band decoder on every disk package the
calibrated tables into an installation with the supplied trial accuracy. -/
theorem stationLaunchInstallation (P : Prior e χ b H) (w : Field x)
    {R G : ℝ} (hR : 0 < R) (hG : 0 < G) :
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∀ {N : ℕ} {k : Scale N} {C₅ : Encoder}
      (A : Slots P k) (E : Code k C₅), FiveCode C₅ → 17 ≤ N → (k.level:ℝ) ≤ C →
      (A.layout.rows:ℝ) ≤ R*N → (k.cols:ℝ)*k.s ≤ R*(N:ℝ)^2 →
      (∀ β, ScalarModel.Stations.boundedAxes k b G
        (fun i s => (P.right β.val β.property).f (A.sample β i s))) →
      ∀ {L : ℝ} (write : ∀ β, Writer w S P A E β L C)
        (pilot : Fin 5 → PilotPlan w P N L C) (_plate : ∀ d, (pilot d).disk = d) (dataBand : Annulus)
        (_dataDegrees : N/C ≤ (dataBand.low:ℝ) ∧ (dataBand.high:ℝ) ≤ C*N)
        (_pilotApart : ∀ d i, Disjoint dataBand.band ((pilot d).bands i).band)
        (_dataTail : ∀ β i, let W := write β
                           let F := (S [(P.z β.val,2*W.σ)]).inverse
                           angularTail H W.approximationError dataBand (F (dilate L⁻¹ (W.T.q i))) ∧
                           angularTail H W.approximationError dataBand (F (dilate L⁻¹ (W.T.p i))))
        (get : ∀ d, Reader w S A (pilot d)),
        (∀ d M r, r ∈ (pilot d).records → ∀ i, predictedBattery (get d) (write ((pilot d).estimate r)) M r i) →
        (∀ β, Module.finrank ℂ (write β).flagIncoming.idle.E = 1) →
        (∀ d, Module.finrank ℂ (get d).flagIncoming.idle.E = 1) →
        ∀ ξ, (∀ β, MarkAccess (write β) ξ) →
        (∀ d β (decode : TripleDecoders (get d) E),
          (∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc))) →
          OnTrial (get d) (write β) decode ξ ∧
          ∀ ρ, ∃ σ, Reduced (atPilot (pilot d) (write β)) ρ σ ∧
            PilotPrice (pilot d) σ (stateMean (write β).field x.D.energy) ∧ Accuracy (pilot d) β σ ∧
            ∀ mask, (pilot d).disk ∈ mask → (get d).placementLoss β mask σ ≤ ξ) →
        ∃ U : Installation w S P k E L C,
          U.ports = A ∧ (∀ β, HEq (U.write β) (write β)) ∧ U.pilot = pilot ∧
          (∀ d, HEq (U.get d) (get d)) ∧
          (∀ β, (U.write β).approximationError = (write β).approximationError) ∧
          (∀ d, (U.get d).approximationError = (get d).approximationError) ∧
          Sound U ξ ∧ ∀ d β ρ, ∃ σ, Reduced (atPilot (U.pilot d) (U.write β)) ρ σ ∧
            Accuracy (U.pilot d) β σ ∧ ∀ mask, (U.pilot d).disk ∈ mask →
              (U.get d).placementLoss β mask σ ≤ ξ := by
  obtain ⟨C₁,hC₁,hSpace⟩ := station_space_threshold (w := w) P hR
  refine ⟨max C₁ (max R G),hC₁.trans (le_max_left _ _),?_⟩
  intro C hC N k C₅ A E hFive hN hLevel hRows hCols hAxes L write pilot plate dataBand
    dataDegrees pilotApart dataTail get hBattery hIdle hReader ξ hMark hTrial
  obtain ⟨hC₁C,hRG⟩ := max_le_iff.mp hC
  obtain ⟨hRC,hGC⟩ := max_le_iff.mp hRG
  have hOne := hC₁.trans hC₁C
  have hN₉ : 9 ≤ N := by omega
  have hRowBound := hRows.trans (mul_le_mul_of_nonneg_right hRC (Nat.cast_nonneg _))
  have hAxes' (β : P.box) := launchBoundedAxes_mono hG hGC (hAxes β)
  obtain ⟨hWriteSpace,hReadSpace⟩ := hSpace C hC₁C A hN hLevel hRows hCols
  have hDecoders (d : Fin 5) := stationBandDecoders (get d) E hFive
  let decode (d : Fin 5) : TripleDecoders (get d) E := (hDecoders d).choose
  have hTrials (d : Fin 5) (β : P.box) := hTrial d β (decode d) (hDecoders d).choose_spec
  let U := stationInstallation A hRowBound hAxes' write pilot plate dataBand dataDegrees pilotApart
    dataTail get (fun d M r hr i _ => hBattery d M r hr i) decode hIdle hReader hN₉ hOne hWriteSpace
    (fun d => hReadSpace (pilot d))
  refine ⟨U,rfl,fun _ => HEq.rfl,rfl,fun _ => HEq.rfl,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro β
    refine ⟨hMark β,fun d => ⟨(hTrials d β).1,stationInstallation_cost U hN₉ hOne β d,?_⟩⟩
    intro ρ
    obtain ⟨σ,hReduced,hPrice,_,_⟩ := (hTrials d β).2 ρ
    exact ⟨σ,hReduced,hPrice⟩
  · intro d β ρ
    obtain ⟨σ,hReduced,_,hAccuracy,hPlacement⟩ := (hTrials d β).2 ρ
    exact ⟨σ,hReduced,hAccuracy,hPlacement⟩

end QG.Scalar.Measurements.Stations
