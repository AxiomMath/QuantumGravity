import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHiddenLab
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadLabBand
import QG.Scalar.Dynamics.Radiation.Shares.BroadCuts

/-! Combining laboratory cuts by their action on the sector waves. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A contractive cut retains the original wave on the selected event and
vanishes on its complement. -/
def BroadWaveMask (q : ∀ m, Shell m → Prop) (P : Op completedHilbert) : Prop :=
  (∀ u, ‖P u‖ ≤ ‖u‖) ∧ ∀ u m, ∀ᵐ k ∂volume,
    (q m k → completedSectors.wave m (P u) k = completedSectors.wave m u k) ∧
    (¬ q m k → completedSectors.wave m (P u) k = 0)

/-- Apply an additional cut while retaining all previously established support
conditions on the input wave. -/
theorem BroadWaveMask.join {q : ∀ m, Shell m → Prop} {P : Op completedHilbert}
    (h : BroadWaveMask q P) {u v b : completedHilbert.E} {d a : ℝ}
    (hv : ‖u-v‖ ≤ a) (hb : ‖u-b‖ ≤ d)
    (hs : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m b k ≠ 0 → q m k) :
    ‖u-P v‖ ≤ a+2*d ∧ ‖P v‖ ≤ ‖v‖ ∧
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (P v) k ≠ 0 →
        q m k ∧ completedSectors.wave m v k ≠ 0 := by
  have hFixed : P b = b := by
    apply completedSectors.ext
    intro m
    filter_upwards [h.2 b m, hs m] with k hk hs
    by_cases hq : q m k
    · exact hk.1 hq
    · have hZero : completedSectors.wave m b k = 0 := by
        by_contra hne
        exact hq (hs hne)
      exact (hk.2 hq).trans hZero.symm
  have hNear : ‖b-P v‖ ≤ d+a := by
    rw [← hFixed, ← map_sub]
    exact (h.1 (b-v)).trans ((norm_sub_le_norm_sub_add_norm_sub b u v).trans
      (add_le_add (by rwa [norm_sub_rev]) hv))
  refine ⟨?_, h.1 v, ?_⟩
  · calc
      _ ≤ ‖u-b‖ + ‖b-P v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ d+(d+a) := add_le_add hb hNear
      _ = _ := by ring
  · intro m
    filter_upwards [h.2 v m] with k hk hn
    have hq : q m k := by
      by_contra hNot
      exact hn (hk.2 hNot)
    exact ⟨hq, fun hZero => hn ((hk.1 hq).trans hZero)⟩

private theorem broad_wave_mask_of_event {q : ∀ m, Shell m → Prop} {P : Op completedHilbert}
    (hNorm : ∀ u, ‖P u‖ ≤ ‖u‖)
    (hEvent : ∀ u m, ∀ᵐ k ∂volume,
      completedSectors.wave m (P u) k = if q m k then completedSectors.wave m u k else 0) :
    BroadWaveMask q P := by
  refine ⟨hNorm, fun u m => ?_⟩
  filter_upwards [hEvent u m] with k hk
  exact ⟨fun hq => hk.trans (ite_eq_left hq), fun hq => hk.trans (ite_eq_right hq)⟩

/-- The strict infrared energy sum defines a contractive laboratory cut. -/
theorem broad_wave_hidden_cut (c : Constants) (l h : ℝ) :
    ∃ P, BroadWaveMask (fun _ k =>
      (∑ i, if c.hbar*‖k i‖ < h then c.hbar*‖k i‖ else 0) ≤ 2*l^(9/10:ℝ)) P := by
  let e (k : Space3) := c.hbar * ‖k‖
  let w (k : Space3) := if e k < h then e k else 0
  have he : Measurable e := measurable_const.mul measurable_norm
  have hw : Measurable w := Measurable.ite (measurableSet_lt he measurable_const)
    he measurable_const
  let O := sharpAdditiveObservable w hw
  let I := Iic (2*l^(9/10:ℝ))
  have hI : MeasurableSet I := measurableSet_Iic
  refine ⟨(O.spectral completedSectors).P I, broad_wave_mask_of_event
    (response_projection_contract (x := base c) _ hI) ?_⟩
  intro u m
  exact O.spectral_event completedSectors I hI m u

/-- The strict infrared energy sum defines a contractive laboratory cut. -/
theorem broad_wave_hidden (c : Constants) (l : ℝ) :
    ∃ P, BroadWaveMask (fun _ k =>
      (∑ i, if c.hbar*‖k i‖ < (l^2)⁻¹ then c.hbar*‖k i‖ else 0) ≤ 2*l^(9/10:ℝ)) P :=
  broad_wave_hidden_cut c l ((l^2)⁻¹)

/-- A Borel event for laboratory energy acts pointwise on the sector waves. -/
theorem broad_wave_energy (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) :
    BroadWaveMask (fun _ k => (freeTotal c.hbar k).1 ∈ I) ((base c).F.energy.P I) := by
  refine broad_wave_mask_of_event (response_projection_contract (x := base c) _ hI) ?_
  intro u m
  exact energy_wave (x := base c) hI m u

/-- A column fixed by the laboratory energy projection is supported on
the corresponding energy event. -/
theorem broad_wave_band_fixed (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {v : completedHilbert.E} (hv : (base c).F.energy.P I v = v) :
    ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 → (freeTotal c.hbar k).1 ∈ I := by
  intro m
  have hEvent := (broad_wave_energy c hI).2 v m
  have hFixed : (completedSectors.fock c.hbar).energy.P I v = v := hv
  filter_upwards [hEvent] with k hk hn
  by_contra hOutside
  exact hn ((congrArg (fun w : completedHilbert.E => completedSectors.wave m w k) hFixed).symm.trans
    (hk.2 hOutside))

end QG.Scalar.Dynamics.Radiation
