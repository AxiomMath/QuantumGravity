import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

/-! The maximum TT event above the active frequency band of a cut impulse. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open private maxTT_measurable maxTT_perm maxTT_update
  from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

variable {c : Constants} {x : Realized c}

/-- The maximum is read on all tensor legs of the actual sector. -/
def impulseMaxTTObservable (c : Constants) (I : Set ℝ) (hI : MeasurableSet I) :
    SpinShellObservable Prop where
  value := ResponseMaxTTIn c I
  measurable := fun σ => (maxTT_measurable c hI σ).mem
  perm := fun π k σ => propext (maxTT_perm c I π k σ)
  tt := fun k σ i p q => propext (maxTT_update c I k σ i p q)

private theorem impulseMaxTT_ignoresActive {I : Set ℝ} (hI : MeasurableSet I)
    {V : Set Space3} (hAbove : ∀ k ∈ V, ∀ e ∈ I, frequency c k < e) :
    (impulseMaxTTObservable c I hI).ignoresActive V := by
  intro n a b e k σ _ hIn
  apply propext
  change ResponseMaxTTIn c I k σ ↔
    ResponseMaxTTIn c I (k ∘ e ∘ Sum.inl) (σ ∘ e ∘ Sum.inl)
  constructor
  · rintro ⟨i, hi, hiI, hMax⟩
    cases h : e.symm i with
    | inl l =>
      have he : e (.inl l) = i := (congrArg e h).symm.trans (e.apply_symm_apply i)
      exact ⟨l, by simpa only [Function.comp_apply, he] using hi,
        by simpa only [Function.comp_apply, he] using hiI,
        fun j hj => by simpa only [Function.comp_apply, he] using hMax (e (.inl j)) hj⟩
    | inr l =>
      have he : e (.inr l) = i := (congrArg e h).symm.trans (e.apply_symm_apply i)
      have hActive := hIn l
      rw [he] at hActive
      exact ((lt_irrefl _) (hAbove (k i) hActive _ hiI)).elim
  · rintro ⟨i, hi, hiI, hMax⟩
    refine ⟨e (.inl i), hi, hiI, fun j hj => ?_⟩
    cases h : e.symm j with
    | inl l =>
      have he : e (.inl l) = j := (congrArg e h).symm.trans (e.apply_symm_apply j)
      simpa only [Function.comp_apply, he] using hMax l (by simpa only [Function.comp_apply, he] using hj)
    | inr l =>
      have he : e (.inr l) = j := (congrArg e h).symm.trans (e.apply_symm_apply j)
      rw [← he]
      exact (hAbove _ (hIn l) _ hiI).le

section Impulse

variable (a : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (B : WhiteBasis)
    {δ R L : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hBand : ∀ k, ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)

local notation "U" => a.W S B (dilate L ((L*t) • f))

include hF hδ hR hL hf hBand

/-- The maximum TT event and its complement commute with the actual
physical kick in either orientation. -/
theorem shifted_impulse_maxTT_event {I : Set ℝ} (hI : MeasurableSet I)
    (hAbove : ∀ k ∈ impulseAnnulus δ R L, ∀ e ∈ I, frequency c k < e)
    {D : Set Prop} (hD : MeasurableSet D) (v : x.H.E) :
    let P := ((impulseMaxTTObservable c I hI).spectral S).P D
    P (U v) = U (P v) ∧ P ((U).symm v) = (U).symm (P v) :=
  shifted_impulse_spin_event a S hF B hδ hR hL hf hBand t
    (impulseAnnulus_measurable δ R L) (Subset.refl _)
    (impulseMaxTTObservable c I hI) (impulseMaxTT_ignoresActive hI hAbove) hD v

/-- On the full physical sectors, either truth value of the maximum TT
test is preserved through the kick and its adjoint. -/
theorem shifted_impulse_maxTT_support {I : Set ℝ} (hI : MeasurableSet I)
    (hAbove : ∀ k ∈ impulseAnnulus δ R L, ∀ e ∈ I, frequency c k < e)
    (p : Prop) {v : x.H.E}
    (hv : Supported x v (fun _ k σ => (ResponseMaxTTIn c I k σ ↔ p))) :
    Supported x (U v) (fun _ k σ => (ResponseMaxTTIn c I k σ ↔ p)) ∧
    Supported x ((U).symm v) (fun _ k σ => (ResponseMaxTTIn c I k σ ↔ p)) := by
  let A := impulseMaxTTObservable c I hI
  let D := ({p} : Set Prop)ᶜ
  have hD : MeasurableSet D := (measurableSet_singleton p).compl
  have hSupport (w : x.H.E) : Supported x w (fun _ k σ => (ResponseMaxTTIn c I k σ ↔ p)) ↔
      (A.spectral S).P D w = 0 := by
    rw [A.event_zero_iff S hD w]
    constructor
    · intro hw n
      have hw' := hw n
      rw [hF] at hw'
      filter_upwards [hw'] with k hk σ hσ
      by_contra h
      exact hσ (propext (hk σ h))
    · intro hw n
      rw [hF]
      filter_upwards [hw n] with k hk σ hσ
      apply Iff.of_eq
      by_contra h
      exact hσ (hk σ h)
  have hZero := (hSupport v).mp hv
  obtain ⟨hForward, hReverse⟩ :=
    shifted_impulse_maxTT_event a S hF B hδ hR hL hf hBand t hI hAbove hD v
  exact ⟨(hSupport _).mpr (hForward.trans (by rw [hZero, map_zero])),
    (hSupport _).mpr (hReverse.trans (by rw [hZero, map_zero]))⟩

end Impulse

end QG.Scalar.Dynamics.Radiation
