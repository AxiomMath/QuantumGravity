import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighLog
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighMatrix
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighPower
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTransport
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

/-! Every prescribed positive weight propagates through the very
same ordered exponential used by the physical inverse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient


variable {n : ℕ} {I K : Set (Time)} {p : Time → Function3}
    {g : Fin n → Param → ℝ → Factor} {P : Fin n → Time → Space3 → Space3 → Mat}

theorem flight_frame_time_high_inverse (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hp : FlightFrameCoefficient I p)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) (m : ℕ) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let w := fun k => flightFrameOffset 2 0 k ^ m
    ∃ C ≥ (0:ℝ), ∀ t ∈ K,
      ∀ {f h : Amp} (hf : Amplitude f) (hh : Amplitude h),
        amplitudePoint hh = W t.1 t.2 (amplitudePoint hf) →
        Amplitude (weightedAmp f w) →
        Amplitude (weightedAmp h w) ∧ normAmp (weightedAmp h w) ≤ C * normAmp (weightedAmp f w) := by
  intro W w
  obtain ⟨U,V,hU,hV,_⟩ := flight_frame_slots
  have hJ := flight_frame_J.1.1
  have estimate (l : List (Fin n)) :
      ∃ C ≥ (0:ℝ), ∀ t ∈ K,
        let H := flightFrameInverse (pilotGrazingLogOp (p t)) (l.map fun i => g i t.1 t.2)
        ∀ {f h : Amp} (hf : Amplitude f) (hh : Amplitude h),
          amplitudePoint hh = H (amplitudePoint hf) →
          Amplitude (weightedAmp f w) →
          Amplitude (weightedAmp h w) ∧ normAmp (weightedAmp h w) ≤ C * normAmp (weightedAmp f w) := by
    induction l with
    | nil =>
      obtain ⟨A,hA,lead⟩ := flight_frame_time_high_log hU hV hJ hI hK hKI hp m
      obtain ⟨C,hC,price⟩ := flight_frame_time_high_power hU m hA
      exact ⟨C,hC,fun t ht => price _ (lead t ht)⟩
    | cons i l ih =>
      obtain ⟨C,hC,last⟩ := ih
      obtain ⟨A,hA,step⟩ := flight_frame_time_high_matrix hU hJ hI hK hKI
        (Nat.succ_pos _) (hg i) m
      obtain ⟨D,hD,price⟩ := flight_frame_time_high_power hU m hA
      refine ⟨C*D,mul_nonneg hC hD,?_⟩
      intro t ht H f h hf hh he hw
      let X := -flightFramePart (g i t.1 t.2)
      let y := NormedSpace.exp X (amplitudePoint hf)
      obtain ⟨hy,ey⟩ := flight_frame_rep y
      obtain ⟨hwy,by'⟩ := price X (step t ht) hf hy ey hw
      obtain ⟨hwh,bh⟩ := last t ht hy hh (by rw [ey]; exact he) hwy
      exact ⟨hwh,bh.trans ((mul_le_mul_of_nonneg_left by' hC).trans_eq (mul_assoc ..).symm)⟩
  simpa only [W,flightFrameTimeUndo,pilotGrazingCorrections,List.map_map,Function.comp_def]
    using estimate (List.finRange n).reverse

end QG.Scalar.Fields
