import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard
import QG.Spectral.Continuous

/-! Exact hard events after either impulse and any measurable outside-energy projection. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open private boundedAdd from QG.Spectral.Continuous

variable {H : Hilbert} {c : Constants} {x : Realized c} {X : Type} [MeasurableSpace X]

/-- The physical energy of every leg at or below the hard frequency threshold. -/
def impulseHardOutsideEnergy (S : Sectors H) (c : Constants) (T : ℝ) : Spectrum H :=
  impulseOutsideEnergy S c (measurableSet_Ioi (a := T))

private theorem impulseOutside_event_commutes (A : SpinShellObservable X) (S : Sectors H)
    (c : Constants) {I D : Set ℝ} (hI : MeasurableSet I) (hD : MeasurableSet D)
    {F : Set X} (hF : MeasurableSet F) (v : H.E) :
    let E := impulseOutsideEnergy S c hI
    let P := (A.spectral S).P F
    P (E.P D v) = E.P D (P v) := by
  intro E P
  apply S.ext
  intro n
  filter_upwards [A.event S F hF (E.P D v) n, A.event S F hF v n,
    impulseOutside_spectral_event S c hI hD (P v) n,
    impulseOutside_spectral_event S c hI hD v n] with k hp hpv he hev
  funext σ
  rw [hp σ, congrFun he σ]
  by_cases hIn : c.mass*(responseBandSums c I k).1 ∈ D
  · rw [ite_eq_left hIn, congrFun (hev.trans (ite_eq_left hIn)) σ, hpv σ]
  · rw [ite_eq_right hIn, congrFun (hev.trans (ite_eq_right hIn)) σ]
    split_ifs <;> rfl

private theorem impulseOutside_cut_support (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {I : Set ℝ} (hI : MeasurableSet I) (D : ℝ) (v : x.H.E) :
    Supported x ((impulseOutsideEnergy S c hI).P (Iic D) v)
      (fun _ k _ => (responseBandSums c I k).1 ≤ D/c.mass) := by
  intro n
  rw [hF]
  filter_upwards [impulseOutside_spectral_event S c hI (measurableSet_Iic (a := D)) v n] with k hk σ hσ
  have hIn : c.mass*(responseBandSums c I k).1 ∈ Iic D := by
    by_contra h
    exact hσ (congrFun (hk.trans (ite_eq_right h)) σ)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  change c.mass*(responseBandSums c I k).1 ≤ D at hIn
  exact (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hIn)

private theorem impulseOutside_cut_error (S : Sectors H) (c : Constants) {I : Set ℝ}
    (hI : MeasurableSet I) (D : ℝ) (v : H.E) :
    let E := impulseOutsideEnergy S c hI
    v - E.P (Iic D) v = E.P (Ioi D) v := by
  intro E
  let A := Iic D
  have hA : MeasurableSet A := measurableSet_Iic
  have hInd : ind A + ind Aᶜ = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ∈ A <;> simp [ind, he]
  have hSum : E.P A v + E.P Aᶜ v = v := by
    rw [← boundedInd E hA, ← boundedInd E hA.compl,
      ← boundedAdd _ (indBB hA) (indBB hA.compl), hInd, boundedOne]
  change v - E.P A v = E.P (Ioi D) v
  calc
    v - E.P A v = (E.P A v + E.P Aᶜ v) - E.P A v := congrArg (· - E.P A v) hSum.symm
    _ = E.P (Ioi D) v := by rw [add_sub_cancel_left]; simp only [A, compl_Iic]

private theorem spin_event_support_iff (A : SpinShellObservable X) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {D : Set X} (hD : MeasurableSet D) (v : x.H.E) :
    Supported x v (fun _ k σ => A.value k σ ∈ D) ↔ (A.spectral S).P Dᶜ v = 0 := by
  rw [A.event_zero_iff S hD.compl v]
  constructor
  · intro h n
    have hn := h n
    rw [hF] at hn
    exact hn.mono (fun _ hk σ hOutside => by by_contra hne; exact hOutside (hk σ hne))
  · intro h n
    rw [hF]
    exact (h n).mono (fun _ hk σ hne => by by_contra hOutside; exact hne (hk σ hOutside))

section Impulse

variable (a : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (B : WhiteBasis)
    {r R L : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)
    {T : ℝ} (hAnnulus : ∀ k ∈ impulseAnnulus r R L, frequency c k ≤ T)

local notation "U" => a.W S B (dilate L ((L*t) • f))
local notation "E" => impulseHardOutsideEnergy S c T

include hF hr hR hL hf hBand hAnnulus

/-- Every measurable hard-patch event that ignores the lower legs commutes
with either orientation of the physical impulse followed by a low-energy projection. -/
theorem shifted_impulse_hard_patch (A : SpinShellObservable X)
    (hA : A.ignoresActive {k | frequency c k ≤ T}) {D : Set X} (hD : MeasurableSet D)
    {F : Set ℝ} (hEvent : MeasurableSet F) (v : x.H.E) :
    let P := (A.spectral S).P D
    P ((E).P F (U v)) = (E).P F (U (P v)) ∧
    P ((E).P F ((U).symm v)) = (E).P F ((U).symm (P v)) := by
  intro P
  have hV : MeasurableSet {k : Space3 | frequency c k ≤ T} :=
    measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
  obtain ⟨hU, hU'⟩ := shifted_impulse_spin_event a S hF B hr hR hL hf hBand t
    hV hAnnulus A hA hD v
  exact ⟨(impulseOutside_event_commutes A S c measurableSet_Ioi hEvent hD (U v)).trans
      (congrArg ((E).P F) hU),
    (impulseOutside_event_commutes A S c measurableSet_Ioi hEvent hD ((U).symm v)).trans
      (congrArg ((E).P F) hU')⟩

/-- The same hard-patch support holds on both projected output vectors. -/
theorem shifted_impulse_hard_patch_support (A : SpinShellObservable X)
    (hA : A.ignoresActive {k | frequency c k ≤ T}) {D : Set X} (hD : MeasurableSet D)
    {F : Set ℝ} (hEvent : MeasurableSet F) {v : x.H.E}
    (hv : Supported x v (fun _ k σ => A.value k σ ∈ D)) :
    Supported x ((E).P F (U v)) (fun _ k σ => A.value k σ ∈ D) ∧
    Supported x ((E).P F ((U).symm v)) (fun _ k σ => A.value k σ ∈ D) := by
  have hZero := (spin_event_support_iff A S hF hD v).mp hv
  obtain ⟨hU, hU'⟩ := shifted_impulse_hard_patch a S hF B hr hR hL hf hBand t hAnnulus A hA hD.compl hEvent v
  exact ⟨(spin_event_support_iff A S hF hD _).mpr (hU.trans (by rw [hZero, map_zero, map_zero])),
    (spin_event_support_iff A S hF hD _).mpr (hU'.trans (by rw [hZero, map_zero, map_zero]))⟩

/-- Keeping the low outside-energy projection preserves the exact hard
fractions and bounds the complementary frequency sum in both orientations. -/
theorem shifted_impulse_hard_group_support {D : ℝ} {v : x.H.E}
    (hv : Supported x v (fun _ k σ => impulseHardGroup c T k σ)) :
    let P := (E).P (Iic D)
    Supported x (P (U v)) (fun _ k σ => impulseHardGroup c T k σ ∧
      (responseBandSums c (Ioi T) k).1 ≤ D/c.mass) ∧
    Supported x (P ((U).symm v)) (fun _ k σ => impulseHardGroup c T k σ ∧
      (responseBandSums c (Ioi T) k).1 ≤ D/c.mass) := by
  let A := impulseHardGroupObservable c T
  have hv' : Supported x v (fun _ k σ => A.value k σ ∈ ({True} : Set Prop)) :=
    fun n => (hv n).mono (fun _ hk σ hσ => propext (iff_true_intro (hk σ hσ)))
  obtain ⟨hU, hU'⟩ := shifted_impulse_hard_patch_support a S hF B hr hR hL hf hBand t hAnnulus A
    (impulseHardGroup_ignoresLow c T) (measurableSet_singleton True) measurableSet_Iic hv'
  intro P
  refine ⟨?_, ?_⟩
  · intro n
    filter_upwards [hU n, impulseOutside_cut_support S hF measurableSet_Ioi D (U v) n] with k hk hLow σ hσ
    exact ⟨(Iff.of_eq (show A.value k σ = True from hk σ hσ)).mpr trivial, hLow σ hσ⟩
  · intro n
    filter_upwards [hU' n, impulseOutside_cut_support S hF measurableSet_Ioi D ((U).symm v) n]
      with k hk hLow σ hσ
    exact ⟨(Iff.of_eq (show A.value k σ = True from hk σ hσ)).mpr trivial, hLow σ hσ⟩

end Impulse
end QG.Scalar.Dynamics.Radiation
