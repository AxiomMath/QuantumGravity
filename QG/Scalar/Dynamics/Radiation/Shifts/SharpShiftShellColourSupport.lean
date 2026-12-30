import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulse
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard

/-! Converting radial cutoffs to frequency masks on the same physical
columns and retaining the spin event through both masks. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

variable {c : Constants} {x : Realized c} {H : Hilbert}

theorem shell_colour_frequency_radius (c : Constants) (k : Space3) :
    frequency c k / c.length = ‖k‖ := by
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  rw [frequency]
  field_simp

theorem shell_colour_frequency_events (S : Sectors H) (c : Constants)
    {B : Set ℝ} (hB : MeasurableSet B) :
    let I := {e : ℝ | e/c.length ∈ B}
    let hI : MeasurableSet I := hB.preimage (measurable_id.div_const c.length)
    impulseActiveEnergy S c.hbar (hB.preimage continuous_norm.measurable) =
      impulseOutsideEnergy S c hI.compl ∧
    impulseActiveEnergy S c.hbar (hB.compl.preimage continuous_norm.measurable) =
      impulseOutsideEnergy S c hI := by
  intro I hI
  constructor
  · unfold impulseOutsideEnergy
    congr 1
    ext k
    change ‖k‖ ∈ B ↔ frequency c k ∉ Iᶜ
    change ‖k‖ ∈ B ↔ ¬ ¬ frequency c k / c.length ∈ B
    rw [shell_colour_frequency_radius, not_not]
  · unfold impulseOutsideEnergy
    congr 1
    ext k
    change ‖k‖ ∉ B ↔ ¬ frequency c k / c.length ∈ B
    rw [shell_colour_frequency_radius]

theorem shell_colour_outside_mask {I D : Set ℝ} (hI : MeasurableSet I)
    (hD : MeasurableSet D) (v : x.H.E) (n : ℕ) :
    x.F.wave n ((impulseOutsideEnergy (housingSectors x) c hI).P D v) =ᵐ[volume]
      fun k => if c.mass*(responseBandSums c I k).1 ∈ D then x.F.wave n v k else 0 :=
  impulseOutside_spectral_event (housingSectors x) c hI hD v n

theorem shell_colour_outside_fixed {I D : Set ℝ} (hI : MeasurableSet I)
    (hD : MeasurableSet D) (v : x.H.E) :
    (impulseOutsideEnergy (housingSectors x) c hI).P D v = v ↔
      Supported x v (fun _ k _ => c.mass*(responseBandSums c I k).1 ∈ D) := by
  let P := (impulseOutsideEnergy (housingSectors x) c hI).P D
  have hMask := shell_colour_outside_mask (x := x) hI hD v
  constructor
  · intro hv
    have hAll : Supported x v (fun _ _ _ => True) :=
      fun _ => Eventually.of_forall fun _ _ _ => trivial
    have hSupp := shell_impulse_mask_support P _ v hMask hAll
    change P v = v at hv
    rw [hv] at hSupp
    exact fun n => (hSupp n).mono fun _ hk σ hσ => (hk σ hσ).2
  · intro hv
    apply (housingSectors x).ext
    intro n
    change x.F.wave n (P v) =ᵐ[volume] x.F.wave n v
    filter_upwards [hMask n, hv n] with k hWave hTest
    rw [hWave]
    by_cases hp : c.mass*(responseBandSums c I k).1 ∈ D
    · exact ite_eq_left hp
    · rw [ite_eq_right hp]
      funext σ
      exact (not_not.mp (fun hne => hp (hTest σ hne))).symm

theorem shell_colour_spin_support (A : SpinShellObservable Prop)
    (p : Prop) (V : Unitary x.H x.H) (v : x.H.E)
    (hComm : ∀ {D : Set Prop}, MeasurableSet D →
      ∀ z : x.H.E, (A.spectral (housingSectors x)).P D (V z) =
        V ((A.spectral (housingSectors x)).P D z))
    (hv : Supported x v (fun _ k σ => A.value k σ ↔ p)) :
    Supported x (V v) (fun _ k σ => A.value k σ ↔ p) := by
  let D := ({p} : Set Prop)ᶜ
  have hD : MeasurableSet D := (measurableSet_singleton p).compl
  have hTruth (q : Prop) : q ∈ D ↔ ¬ (q ↔ p) :=
    not_congr ⟨Iff.of_eq, propext⟩
  have hSupport (z : x.H.E) : Supported x z (fun _ k σ => A.value k σ ↔ p) ↔
      (A.spectral (housingSectors x)).P D z = 0 := by
    rw [A.event_zero_iff _ hD z]
    constructor
    · intro hz n
      exact (hz n).mono fun _ hk σ hOut => by
        by_contra hne
        exact (hTruth _).mp hOut (hk σ hne)
    · intro hz n
      exact (hz n).mono fun _ hk σ hne => by
        by_contra hOut
        exact hne (hk σ ((hTruth _).mpr hOut))
  exact (hSupport _).mpr ((hComm hD v).trans (by rw [(hSupport _).mp hv, map_zero]))

end QG.Scalar.Dynamics.Radiation
